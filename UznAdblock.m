//
//  UznAdblock.m
//  UZN 1.9.0+ iOS HLS adblock dylib (version detected at runtime; for Sideloadly dylib injection).
//
//  Build on macOS with the iOS SDK:
//    xcrun --sdk iphoneos clang -dynamiclib -arch arm64 \
//      -isysroot "$(xcrun --sdk iphoneos --show-sdk-path)" \
//      -miphoneos-version-min=15.0 -fobjc-arc \
//      -framework Foundation -framework WebKit \
//      fishhook.c UznAdblock.m -o UznAdblock.dylib
//
//  The dylib is a wrapper around the same heuristic that was verified on
//  Android (HlsAdsParser + HlsProxy). Dart AOT is never modified: all HLS
//  traffic is intercepted at the mpv C ABI, and WebKit ads are blocked with
//  a WKContentRuleList.
//

#import <Foundation/Foundation.h>
#import <WebKit/WebKit.h>
#import <CoreGraphics/CoreGraphics.h>
#include <dlfcn.h>
#include <mach-o/dyld.h>
#include <netinet/in.h>
#include <arpa/inet.h>
#include <objc/runtime.h>
#include <pthread.h>
#include <signal.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>
#include "fishhook.h"

#pragma mark - diagnostics

// Write a file into the app Documents so we can verify the dylib actually
// loaded and which hooks fired, without needing a Mac console.
static void UATrace(NSString *message) {
    static NSString *path = nil;
    static dispatch_once_t once;
    dispatch_once(&once, ^{
        path = [NSHomeDirectory() stringByAppendingPathComponent:@"Documents/uzn-adblock-trace.txt"];
    });
    NSString *line = [NSString stringWithFormat:@"%@ %@\n", [NSDate date], message];
    NSFileHandle *handle = [NSFileHandle fileHandleForWritingAtPath:path];
    if (handle) {
        [handle seekToEndOfFile];
        [handle writeData:[line dataUsingEncoding:NSUTF8StringEncoding]];
        [handle closeFile];
    } else {
        [line writeToFile:path atomically:YES encoding:NSUTF8StringEncoding error:nil];
    }
    NSLog(@"[UznAdblock] %@", message);
}

#pragma mark - mpv ABI

typedef int (*UACommandFn)(void *ctx, const char **args);
typedef int (*UACommandAsyncFn)(void *ctx, uint64_t userdata, const char **args);
typedef int (*UACommandStringFn)(void *ctx, const char *command);
typedef int (*UASetPropertyStringFn)(void *ctx, const char *name, const char *value);
typedef int (*UASetOptionStringFn)(void *ctx, const char *name, const char *value);
typedef int (*UASetOptionFn)(void *ctx, const char *name, int format, void *data);
typedef char *(*UAGetPropertyStringFn)(void *ctx, const char *name);
typedef void (*UAFreeFn)(void *ptr);

static UACommandFn orig_mpv_command = NULL;
static UACommandAsyncFn orig_mpv_command_async = NULL;
static UACommandStringFn orig_mpv_command_string = NULL;
static UASetPropertyStringFn orig_mpv_set_property_string = NULL;
static UASetOptionStringFn orig_mpv_set_option_string = NULL;
static UASetOptionFn orig_mpv_set_option = NULL;
static UAGetPropertyStringFn orig_mpv_get_property_string = NULL;
static UAFreeFn orig_mpv_free = NULL;

static void *UAFindMPVSymbol(const char *name) {
    void *symbol = dlsym(RTLD_DEFAULT, name);
    if (symbol) return symbol;
    for (uint32_t i = 0; i < _dyld_image_count(); i++) {
        const char *path = _dyld_get_image_name(i);
        if (!path || !strstr(path, "libmpv")) continue;
        void *handle = dlopen(path, RTLD_LAZY | RTLD_NOLOAD);
        if (!handle) continue;
        symbol = dlsym(handle, name);
        dlclose(handle);
        if (symbol) return symbol;
    }
    return NULL;
}

// mpv stores ad-request headers as a comma separated list of "Field: value"
// pairs in options/http-header-fields. Accept newlines as well.
static NSDictionary<NSString *, NSString *> *UAHeadersForHandle(void *handle) {
    NSMutableDictionary *headers = [NSMutableDictionary dictionary];
    if (!handle || !orig_mpv_get_property_string) return headers;
    char *raw = orig_mpv_get_property_string(handle, "options/http-header-fields");
    if (!raw) return headers;
    NSString *text = [NSString stringWithUTF8String:raw] ?: @"";
    if (orig_mpv_free) orig_mpv_free(raw);
    NSCharacterSet *separators = [NSCharacterSet characterSetWithCharactersInString:@",\n"];
    for (NSString *piece in [text componentsSeparatedByCharactersInSet:separators]) {
        NSRange colon = [piece rangeOfString:@":"];
        if (colon.location == NSNotFound) continue;
        NSString *key = [[piece substringToIndex:colon.location] stringByTrimmingCharactersInSet:[NSCharacterSet whitespaceCharacterSet]];
        NSString *value = [[piece substringFromIndex:NSMaxRange(colon)] stringByTrimmingCharactersInSet:[NSCharacterSet whitespaceCharacterSet]];
        if (key.length && value.length) headers[key] = value;
    }
    return headers;
}

#pragma mark - HLS heuristic (parity with Android HlsAdsParser)

static BOOL UAIsManifestURL(NSString *url) {
    NSString *lower = [url lowercaseString];
    return [lower containsString:@"m3u8"] || [lower containsString:@".m3u"];
}

static NSArray<NSString *> *UALines(NSString *text) {
    return [text componentsSeparatedByCharactersInSet:[NSCharacterSet newlineCharacterSet]];
}

static NSString *UATrim(NSString *line) {
    return [line stringByTrimmingCharactersInSet:[NSCharacterSet whitespaceCharacterSet]];
}

static BOOL UAIsSegmentLine(NSString *line) {
    return line.length > 0 && ![line hasPrefix:@"#"];
}

// Segment ordinals, not line numbers. This matches HlsAdsParser.getSegments().
static NSArray<NSString *> *UASegments(NSArray<NSString *> *lines) {
    NSMutableArray *result = [NSMutableArray array];
    for (NSString *raw in lines) {
        NSString *line = UATrim(raw);
        if (UAIsSegmentLine(line)) [result addObject:line];
    }
    return result;
}

static NSString *UAStructuralIdentifier(NSString *url) {
    NSRange scheme = [url rangeOfString:@"://"];
    if (scheme.location != NSNotFound) {
        NSUInteger from = NSMaxRange(scheme);
        NSRange slash = [url rangeOfString:@"/" options:0 range:NSMakeRange(from, url.length - from)];
        return slash.location != NSNotFound ? [url substringToIndex:slash.location] : url;
    }
    NSRange lastSlash = [url rangeOfString:@"/" options:NSBackwardsSearch];
    return lastSlash.location != NSNotFound ? [url substringToIndex:lastSlash.location] : @"NO_PATH";
}

static NSIndexSet *UAMinorityGroup(NSDictionary<NSString *, NSMutableArray *> *groups) {
    NSUInteger total = 0, maxGroup = 0;
    for (NSArray *group in groups.allValues) {
        total += group.count;
        maxGroup = MAX(maxGroup, group.count);
    }
    if (maxGroup * 2 <= total) return [NSIndexSet indexSet];
    NSMutableIndexSet *ads = [NSMutableIndexSet indexSet];
    for (NSArray *group in groups.allValues) {
        if (group.count < maxGroup) for (NSNumber *index in group) [ads addIndex:index.unsignedIntegerValue];
    }
    return ads;
}

static NSDictionary<NSString *, NSMutableArray *> *UAGroupBy(NSString * (^classifier)(NSString *), NSArray<NSString *> *segments) {
    NSMutableDictionary *groups = [NSMutableDictionary dictionary];
    for (NSUInteger i = 0; i < segments.count; i++) {
        NSString *key = classifier(segments[i]);
        if (!groups[key]) groups[key] = [NSMutableArray array];
        [groups[key] addObject:@(i)];
    }
    return groups;
}

static NSString *UAPrefix(NSString *segment, NSUInteger length) {
    return segment.length > length ? [segment substringToIndex:length] : segment;
}

static NSInteger UAOptimalPrefixLength(NSArray<NSString *> *segments) {
    if (segments.count < 2) return -1;
    NSUInteger shortest = NSUIntegerMax;
    for (NSString *segment in segments) shortest = MIN(shortest, segment.length);
    if (shortest <= 9) return -1;                 // 5 + 4 reserved digits
    NSInteger best = -1;
    double highest = 0.0;
    for (NSUInteger length = 5; length < shortest - 4; length++) {
        NSUInteger candidate = length;
        NSDictionary *groups = UAGroupBy(^NSString *(NSString *value) { return UAPrefix(value, candidate); }, segments);
        NSUInteger groupCount = groups.count, maxGroup = 0;
        for (NSArray *group in groups.allValues) maxGroup = MAX(maxGroup, group.count);
        if (groupCount <= 1 || groupCount > 10) continue;
        double score = (double)maxGroup / segments.count;
        if (score >= 0.85 && score > highest) { highest = score; best = (NSInteger)length; }
    }
    return best;
}

static NSIndexSet *UAAdsByFilename(NSArray<NSString *> *segments) {
    if (segments.count < 2) return [NSIndexSet indexSet];
    NSDictionary *groups = UAGroupBy(^NSString *(NSString *value) { return UAStructuralIdentifier(value); }, segments);
    if (groups.count > 1 && groups.count <= 10) return UAMinorityGroup(groups);
    NSInteger prefixLength = UAOptimalPrefixLength(segments);
    if (prefixLength < 0) return [NSIndexSet indexSet];
    NSUInteger length = (NSUInteger)prefixLength;
    groups = UAGroupBy(^NSString *(NSString *value) { return UAPrefix(value, length); }, segments);
    if (groups.count <= 1 || groups.count > 10) return [NSIndexSet indexSet];
    return UAMinorityGroup(groups);
}

static NSIndexSet *UAAdsByDiscontinuity(NSArray<NSString *> *lines) {
    NSMutableArray *blocks = [NSMutableArray array];
    NSMutableArray *current = [NSMutableArray array];
    NSUInteger segmentIndex = 0;
    for (NSString *raw in lines) {
        NSString *line = UATrim(raw);
        if ([line isEqualToString:@"#EXT-X-DISCONTINUITY"]) {
            if (current.count) [blocks addObject:[current copy]];
            current = [NSMutableArray array];
        } else if (UAIsSegmentLine(line)) {
            [current addObject:@(segmentIndex++)];
        }
    }
    if (current.count) [blocks addObject:[current copy]];
    if (blocks.count < 2) return [NSIndexSet indexSet];
    NSArray *analysis = [blocks subarrayWithRange:NSMakeRange(0, blocks.count - 1)];

    NSMutableDictionary<NSNumber *, NSNumber *> *frequency = [NSMutableDictionary dictionary];
    for (NSArray *block in analysis) {
        NSNumber *size = @(block.count);
        frequency[size] = @(frequency[size].unsignedIntegerValue + 1);
    }
    NSInteger modeSize = -1, maxFrequency = -1;
    for (NSNumber *size in frequency.allKeys) {
        NSInteger f = frequency[size].integerValue;
        if (f > maxFrequency || (f == maxFrequency && size.integerValue > modeSize)) {
            maxFrequency = f;
            modeSize = size.integerValue;
        }
    }
    if (modeSize <= 0) return [NSIndexSet indexSet];

    NSMutableIndexSet *ads = [NSMutableIndexSet indexSet];
    NSUInteger minorityBlocks = 0, maxBlock = 0;
    for (NSArray *block in analysis) {
        maxBlock = MAX(maxBlock, block.count);
        if (block.count < (double)modeSize * 0.75) {
            minorityBlocks++;
            for (NSNumber *index in block) [ads addIndex:index.unsignedIntegerValue];
        }
    }
    if (minorityBlocks == 0 && (NSUInteger)modeSize * 2 < maxBlock) {
        for (NSArray *block in analysis) {
            if (block.count <= (NSUInteger)modeSize) {
                minorityBlocks++;
                for (NSNumber *index in block) [ads addIndex:index.unsignedIntegerValue];
            }
        }
    }
    double minutes = 0;
    for (NSString *line in lines) {
        if ([line hasPrefix:@"#EXTINF:"]) {
            NSString *value = [line substringFromIndex:8];
            NSRange comma = [value rangeOfString:@","];
            NSString *number = comma.location != NSNotFound ? [value substringToIndex:comma.location] : value;
            minutes += [number doubleValue] / 60.0;
        }
    }
    NSUInteger limit = minutes <= 30 ? 3 : (minutes <= 60 ? 4 : (minutes <= 90 ? 5 : 6));
    return (minorityBlocks > 0 && minorityBlocks <= limit) ? ads : [NSIndexSet indexSet];
}

static NSIndexSet *UALegacyAds(NSArray<NSString *> *lines) {
    NSIndexSet *ads = UAAdsByFilename(UASegments(lines));
    return ads.count ? ads : UAAdsByDiscontinuity(lines);
}

static NSString *UACleanManifest(NSString *manifest) {
    if (![manifest containsString:@"#EXT-X-ENDLIST"]) return manifest;
    NSArray *lines = UALines(manifest);
    NSIndexSet *ads = UALegacyAds(lines);
    if (!ads.count) return manifest;

    NSMutableArray *out = [NSMutableArray array];
    NSUInteger segmentIndex = 0;
    BOOL skipping = NO;
    for (NSString *raw in lines) {
        NSString *line = UATrim(raw);
        if (!line.length) continue;
        if ([line hasPrefix:@"#EXTINF"] && [ads containsIndex:segmentIndex]) {
            skipping = YES;
            continue;
        }
        if (UAIsSegmentLine(line)) {
            BOOL drop = skipping || [ads containsIndex:segmentIndex];
            segmentIndex++;
            skipping = NO;
            if (drop) continue;
        } else if (skipping) {
            continue;
        }
        [out addObject:line];
    }

    NSMutableArray *clean = [NSMutableArray array];
    for (NSUInteger i = 0; i < out.count; i++) {
        NSString *line = out[i];
        if ([line isEqualToString:@"#EXT-X-DISCONTINUITY"]) {
            BOOL prevBoundary = i == 0 || [out[i - 1] isEqualToString:@"#EXT-X-DISCONTINUITY"];
            NSString *next = i + 1 < out.count ? out[i + 1] : nil;
            BOOL nextBoundary = !next || [next isEqualToString:@"#EXT-X-DISCONTINUITY"] || [next isEqualToString:@"#EXT-X-ENDLIST"];
            if (prevBoundary || nextBoundary) continue;
        }
        [clean addObject:line];
    }
    NSLog(@"[UznAdblock] legacy removed %lu segments", (unsigned long)ads.count);
    return [clean componentsJoinedByString:@"\n"];
}

#pragma mark - local proxy

@interface UAProxy : NSObject
@property (nonatomic, strong) NSMutableDictionary<NSString *, NSDictionary *> *tokens;
@property (nonatomic, assign) int listenFD;
+ (instancetype)shared;
- (NSString *)newTokenForURL:(NSString *)url headers:(NSDictionary *)headers;
- (NSString *)rewriteURL:(NSString *)url headers:(NSDictionary *)headers;
- (NSString *)rewriteManifest:(NSString *)manifest base:(NSString *)base token:(NSString *)token headers:(NSDictionary *)headers;
@end

static NSString *UAQueryValue(NSString *query, NSString *key) {
    for (NSString *pair in [query componentsSeparatedByString:@"&"]) {
        NSArray *kv = [pair componentsSeparatedByString:@"="];
        if (kv.count == 2 && [kv[0] isEqualToString:key]) {
            return [[kv[1] stringByReplacingOccurrencesOfString:@"+" withString:@" "]
                    stringByRemovingPercentEncoding] ?: kv[1];
        }
    }
    return nil;
}

static NSData *UAFetch(NSString *target, NSDictionary *headers, NSURLResponse **outResponse, NSError **outError) {
    NSMutableURLRequest *request = [NSMutableURLRequest requestWithURL:[NSURL URLWithString:target]
                                                          cachePolicy:NSURLRequestReloadIgnoringCacheData
                                                      timeoutInterval:20];
    for (NSString *key in headers) {
        if ([key caseInsensitiveCompare:@"Host"] == NSOrderedSame) continue;
        [request setValue:headers[key] forHTTPHeaderField:key];
    }
    [request setValue:@"identity" forHTTPHeaderField:@"Accept-Encoding"];
    dispatch_semaphore_t semaphore = dispatch_semaphore_create(0);
    __block NSData *body = nil;
    __block NSURLResponse *response = nil;
    __block NSError *error = nil;
    [[[NSURLSession sharedSession] dataTaskWithRequest:request completionHandler:^(NSData *data, NSURLResponse *resp, NSError *err) {
        body = data; response = resp; error = err;
        dispatch_semaphore_signal(semaphore);
    }] resume];
    dispatch_semaphore_wait(semaphore, dispatch_time(DISPATCH_TIME_NOW, 25 * NSEC_PER_SEC));
    if (outResponse) *outResponse = response;
    if (outError) *outError = error;
    return body;
}

static NSString *UAEncodeURL(NSString *url) {
    return [url stringByAddingPercentEncodingWithAllowedCharacters:[NSCharacterSet alphanumericCharacterSet]] ?: url;
}

// Resolves a playlist URI. Child manifests MUST go through /m3u8 with a fresh
// token so they get cleaned too; plain segments go through /seg. The original
// code routed every URI to /seg, which left root-relative .ts paths untouched.
static NSString *UAProxyRoute(NSString *absolute, NSString *token, NSDictionary *headers, int port) {
    if (UAIsManifestURL(absolute)) {
        NSString *childToken = [[UAProxy shared] newTokenForURL:absolute headers:headers];
        return [NSString stringWithFormat:@"http://127.0.0.1:%d/m3u8?t=%@", port, childToken];
    }
    return [NSString stringWithFormat:@"http://127.0.0.1:%d/seg?t=%@&u=%@", port, token, UAEncodeURL(absolute)];
}

static void *UAAcceptLoop(void *context);

@implementation UAProxy

+ (instancetype)shared {
    static UAProxy *instance;
    static dispatch_once_t once;
    dispatch_once(&once, ^{ instance = [UAProxy new]; });
    return instance;
}

- (instancetype)init {
    if (self = [super init]) {
        _tokens = [NSMutableDictionary dictionary];
        _listenFD = -1;
        [self start];
    }
    return self;
}

- (void)start {
    _listenFD = socket(AF_INET, SOCK_STREAM, 0);
    if (_listenFD < 0) return;
    int reuse = 1;
    setsockopt(_listenFD, SOL_SOCKET, SO_REUSEADDR, &reuse, sizeof(reuse));
    struct sockaddr_in address;
    memset(&address, 0, sizeof(address));
    address.sin_family = AF_INET;
    address.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    address.sin_port = 0;
    if (bind(_listenFD, (struct sockaddr *)&address, sizeof(address)) < 0 || listen(_listenFD, 32) < 0) {
        close(_listenFD);
        _listenFD = -1;
        return;
    }
    pthread_t thread;
    pthread_create(&thread, NULL, UAAcceptLoop, (__bridge void *)self);
    NSLog(@"[UznAdblock] proxy started on port %d", [self port]);
}

- (int)port {
    if (_listenFD < 0) return 0;
    struct sockaddr_in address;
    socklen_t length = sizeof(address);
    if (getsockname(_listenFD, (struct sockaddr *)&address, &length) == 0) return ntohs(address.sin_port);
    return 0;
}

- (NSString *)newTokenForURL:(NSString *)url headers:(NSDictionary *)headers {
    NSString *token = [[NSUUID UUID] UUIDString];
    @synchronized (_tokens) {
        _tokens[token] = @{@"url": url,
                           @"headers": headers ?: @{},
                           @"time": @(NSDate.date.timeIntervalSince1970)};
    }
    return token;
}

- (NSString *)rewriteURL:(NSString *)url headers:(NSDictionary *)headers {
    if (!UAIsManifestURL(url)) return url;
    NSString *lower = [url lowercaseString];
    if ([lower hasPrefix:@"http://127.0.0.1"] || [lower hasPrefix:@"http://localhost"]) return url;
    NSString *token = [self newTokenForURL:url headers:headers];
    return [NSString stringWithFormat:@"http://127.0.0.1:%d/m3u8?t=%@", [self port], token];
}

- (NSString *)rewriteManifest:(NSString *)manifest base:(NSString *)base token:(NSString *)token headers:(NSDictionary *)headers {
    NSMutableArray *out = [NSMutableArray array];
    for (NSString *raw in UALines(manifest)) {
        NSString *line = raw;
        if (UAIsSegmentLine(line)) {
            NSString *absolute = [[NSURL URLWithString:line relativeToURL:[NSURL URLWithString:base]] absoluteString];
            if (absolute.length) {
                line = UAProxyRoute(absolute, token, headers, [self port]);
            }
        } else {
            NSRange marker = [line rangeOfString:@"URI=\""];
            if (marker.location != NSNotFound) {
                NSUInteger from = NSMaxRange(marker);
                NSRange end = [line rangeOfString:@"\"" options:0 range:NSMakeRange(from, line.length - from)];
                if (end.location != NSNotFound) {
                    NSString *value = [line substringWithRange:NSMakeRange(from, end.location - from)];
                    NSString *absolute = [[NSURL URLWithString:value relativeToURL:[NSURL URLWithString:base]] absoluteString];
                    if (absolute.length) {
                        NSString *replacement;
                        if (UAIsManifestURL(absolute)) {
                            NSString *childToken = [self newTokenForURL:absolute headers:headers];
                            replacement = [NSString stringWithFormat:@"URI=\"http://127.0.0.1:%d/m3u8?t=%@\"", [self port], childToken];
                        } else {
                            replacement = [NSString stringWithFormat:@"URI=\"http://127.0.0.1:%d/key?t=%@&u=%@\"",
                                           [self port], token, UAEncodeURL(absolute)];
                        }
                        line = [line stringByReplacingCharactersInRange:NSMakeRange(marker.location, NSMaxRange(end) - marker.location)
                                                            withString:replacement];
                    }
                }
            }
        }
        [out addObject:line];
    }
    return [out componentsJoinedByString:@"\n"];
}

- (NSDictionary *)tokenInfo:(NSString *)token {
    if (!token.length) return nil;
    @synchronized (_tokens) { return _tokens[token]; }
}

- (void)handleClient:(int)fd {
    char buffer[16384];
    ssize_t count = recv(fd, buffer, sizeof(buffer) - 1, 0);
    if (count <= 0) return;
    buffer[count] = 0;
    NSString *request = [[NSString alloc] initWithUTF8String:buffer] ?: @"";
    NSString *firstLine = [request componentsSeparatedByString:@"\r\n"].firstObject ?: @"";
    NSArray *parts = [firstLine componentsSeparatedByString:@" "];
    if (parts.count < 2) return;
    NSString *path = parts[1];
    NSRange question = [path rangeOfString:@"?"];
    NSString *route = question.location != NSNotFound ? [path substringToIndex:question.location] : path;
    NSString *query = question.location != NSNotFound ? [path substringFromIndex:NSMaxRange(question)] : @"";
    NSString *token = UAQueryValue(query, @"t");
    NSDictionary *info = [self tokenInfo:token];
    if (!info) {
        NSString *text = @"token expired";
        NSString *response = [NSString stringWithFormat:@"HTTP/1.1 404 Not Found\r\nContent-Length: %lu\r\nConnection: close\r\n\r\n%@", (unsigned long)text.length, text];
        send(fd, response.UTF8String, response.length, 0);
        return;
    }

    NSString *target = info[@"url"];
    NSString *encoded = UAQueryValue(query, @"u");
    if (encoded.length) target = [encoded stringByRemovingPercentEncoding] ?: target;
    NSMutableDictionary *headers = [info[@"headers"] mutableCopy] ?: [NSMutableDictionary dictionary];

    // Forward per-request headers (e.g. Range) from mpv's HTTP client.
    NSArray *requestLines = [request componentsSeparatedByString:@"\r\n"];
    for (NSUInteger i = 1; i < requestLines.count; i++) {
        NSRange colon = [requestLines[i] rangeOfString:@":"];
        if (colon.location == NSNotFound) continue;
        NSString *key = [requestLines[i] substringToIndex:colon.location];
        NSString *value = UATrim([requestLines[i] substringFromIndex:NSMaxRange(colon)]);
        if (!key.length || !value.length) continue;
        if ([key caseInsensitiveCompare:@"Host"] == NSOrderedSame) continue;
        headers[key] = value;
    }

    NSURLResponse *response = nil;
    NSError *error = nil;
    NSData *body = UAFetch(target, headers, &response, &error);
    if (!body && headers.count) {
        NSLog(@"[UznAdblock] fetch failed (%@), retry without custom headers", error.localizedDescription);
        body = UAFetch(target, @{}, &response, &error);
    }
    if (!body) {
        // Fail open: redirect to the origin instead of breaking playback.
        NSString *text = error.localizedDescription ?: @"fetch failed";
        NSString *safe = [[target stringByReplacingOccurrencesOfString:@"\r" withString:@""]
                          stringByReplacingOccurrencesOfString:@"\n" withString:@""];
        NSLog(@"[UznAdblock] fetch failed (%@), redirect to origin: %@", text, safe);
        NSString *reply = [NSString stringWithFormat:@"HTTP/1.1 302 Found\r\nLocation: %@\r\nContent-Length: 0\r\nCache-Control: no-store\r\nConnection: close\r\n\r\n", safe];
        send(fd, reply.UTF8String, reply.length, 0);
        return;
    }

    if ([route isEqualToString:@"/m3u8"]) {
        NSString *manifest = [[NSString alloc] initWithData:body encoding:NSUTF8StringEncoding] ?: @"";
        NSString *base = response.URL.absoluteString ?: target;
        NSString *before = manifest;
        manifest = UACleanManifest(manifest);
        manifest = [self rewriteManifest:manifest base:base token:token headers:headers];
        UATrace([NSString stringWithFormat:@"manifest %@ bytes=%lu->%lu endlist=%@ rewritten=%@",
                 target, (unsigned long)before.length, (unsigned long)manifest.length,
                 [before containsString:@"#EXT-X-ENDLIST"] ? @"yes" : @"no",
                 [before isEqualToString:manifest] ? @"no" : @"yes"]);
        body = [manifest dataUsingEncoding:NSUTF8StringEncoding];
    }
    NSString *type = ([route isEqualToString:@"/m3u8"]) ? @"application/vnd.apple.mpegurl" : (response.MIMEType ?: @"application/octet-stream");
    NSString *head = [NSString stringWithFormat:@"HTTP/1.1 200 OK\r\nContent-Type: %@\r\nContent-Length: %lu\r\nCache-Control: no-store\r\nAccess-Control-Allow-Origin: *\r\nConnection: close\r\n\r\n",
                      type, (unsigned long)body.length];
    send(fd, head.UTF8String, head.length, 0);
    const char *bytes = body.bytes;
    NSUInteger sent = 0;
    while (sent < body.length) {
        ssize_t written = send(fd, bytes + sent, body.length - sent, 0);
        if (written <= 0) break;
        sent += (NSUInteger)written;
    }
}

@end

static void *UAAcceptLoop(void *context) {
    UAProxy *proxy = (__bridge UAProxy *)context;
    while (proxy.listenFD >= 0) {
        int client = accept(proxy.listenFD, NULL, NULL);
        if (client < 0) break;
        @autoreleasepool { [proxy handleClient:client]; }
        close(client);
    }
    return NULL;
}

#pragma mark - mpv hooks

static NSString *UARewriteIfNeeded(NSString *url, void *handle) {
    if (!UAIsManifestURL(url)) return url;
    NSString *result = [[UAProxy shared] rewriteURL:url headers:UAHeadersForHandle(handle)];
    UATrace([NSString stringWithFormat:@"rewrite %@ -> %@", url, result]);
    return result;
}

static int my_mpv_command(void *ctx, const char **args) {
    if (args && args[0] && strcmp(args[0], "loadfile") == 0 && args[1]) {
        NSString *url = [NSString stringWithUTF8String:args[1]] ?: @"";
        NSString *rewritten = UARewriteIfNeeded(url, ctx);
        if (![rewritten isEqualToString:url]) {
            const char *mode = (args[2] && args[2][0]) ? args[2] : "replace";
            const char *newArgs[] = { args[0], rewritten.UTF8String, mode, NULL };
            return orig_mpv_command(ctx, newArgs);
        }
    }
    return orig_mpv_command(ctx, args);
}

static int my_mpv_command_async(void *ctx, uint64_t userdata, const char **args) {
    if (args && args[0] && strcmp(args[0], "loadfile") == 0 && args[1]) {
        NSString *url = [NSString stringWithUTF8String:args[1]] ?: @"";
        NSString *rewritten = UARewriteIfNeeded(url, ctx);
        if (![rewritten isEqualToString:url]) {
            const char *mode = (args[2] && args[2][0]) ? args[2] : "replace";
            const char *newArgs[] = { args[0], rewritten.UTF8String, mode, NULL };
            return orig_mpv_command_async(ctx, userdata, newArgs);
        }
    }
    return orig_mpv_command_async(ctx, userdata, args);
}

// mpv_command_string takes one command line, e.g. `loadfile <url> replace`.
// UZN's Swift layer uses this instead of mpv_command in some code paths.
static int my_mpv_command_string(void *ctx, const char *command) {
    if (command && strncmp(command, "loadfile ", 9) == 0) {
        const char *cursor = command + 9;
        while (*cursor == ' ' || *cursor == '\t') cursor++;
        const char *end = cursor;
        while (*end && *end != ' ' && *end != '\t') end++;
        if (end > cursor) {
            NSString *url = [[NSString alloc] initWithBytes:cursor length:(NSUInteger)(end - cursor) encoding:NSUTF8StringEncoding] ?: @"";
            NSString *rewritten = UARewriteIfNeeded(url, ctx);
            if (![rewritten isEqualToString:url]) {
                NSString *line = [NSString stringWithFormat:@"loadfile %s%s", rewritten.UTF8String, end];
                return orig_mpv_command_string(ctx, line.UTF8String);
            }
        }
    }
    return orig_mpv_command_string(ctx, command);
}

static BOOL UAIsPathProperty(const char *name) {
    return name && (strcmp(name, "path") == 0 ||
                    strcmp(name, "stream-open-filename") == 0 ||
                    strcmp(name, "file") == 0);
}

static int my_mpv_set_property_string(void *ctx, const char *name, const char *value) {
    if (UAIsPathProperty(name) && value) {
        NSString *url = [NSString stringWithUTF8String:value] ?: @"";
        NSString *rewritten = UARewriteIfNeeded(url, ctx);
        if (![rewritten isEqualToString:url]) {
            return orig_mpv_set_property_string(ctx, name, rewritten.UTF8String);
        }
    }
    return orig_mpv_set_property_string(ctx, name, value);
}

// mpv_set_option_string is the other way UZN's Swift layer feeds a URL to mpv.
static int my_mpv_set_option_string(void *ctx, const char *name, const char *value) {
    if (UAIsPathProperty(name) && value) {
        NSString *url = [NSString stringWithUTF8String:value] ?: @"";
        NSString *rewritten = UARewriteIfNeeded(url, ctx);
        if (![rewritten isEqualToString:url]) {
            return orig_mpv_set_option_string(ctx, name, rewritten.UTF8String);
        }
    }
    return orig_mpv_set_option_string(ctx, name, value);
}

// mpv_set_option with MPV_FORMAT_STRING (1) also carries a char* string.
static int my_mpv_set_option(void *ctx, const char *name, int format, void *data) {
    if (UAIsPathProperty(name) && format == 1 && data) {
        const char *value = *(const char **)data;
        if (value) {
            NSString *url = [NSString stringWithUTF8String:value] ?: @"";
            NSString *rewritten = UARewriteIfNeeded(url, ctx);
            if (![rewritten isEqualToString:url]) {
                const char *newValue = rewritten.UTF8String;
                return orig_mpv_set_option(ctx, name, format, (void *)&newValue);
            }
        }
    }
    return orig_mpv_set_option(ctx, name, format, data);
}

#pragma mark - WebKit content blocker

static NSArray<NSString *> *UAAdHosts(void) {
    NSArray *paths = @[[NSHomeDirectory() stringByAppendingPathComponent:@"Documents/adblock/ads.txt"],
                       [[NSBundle mainBundle] pathForResource:@"ads" ofType:@"txt" inDirectory:@"adblock"]];
    for (NSString *path in paths) {
        if (!path || ![[NSFileManager defaultManager] fileExistsAtPath:path]) continue;
        NSString *text = [NSString stringWithContentsOfFile:path encoding:NSUTF8StringEncoding error:nil] ?: @"";
        NSMutableArray *hosts = [NSMutableArray array];
        for (NSString *raw in [text componentsSeparatedByString:@"\n"]) {
            NSString *line = UATrim(raw);
            if (!line.length || [line hasPrefix:@"#"] || [line hasPrefix:@"regex:"]) continue;
            if ([line hasPrefix:@"host:"]) line = [line substringFromIndex:5];
            if (line.length) [hosts addObject:line];
        }
        return hosts;
    }
    return @[];
}

static void UACompileRules(NSString *identifier, NSString *json, WKWebViewConfiguration *configuration, BOOL retry);

static void UAInstallContentBlocker(WKWebViewConfiguration *configuration) {
    if (!configuration) return;
    NSArray *hosts = UAAdHosts();
    if (!hosts.count) return;
    NSMutableArray *rules = [NSMutableArray array];
    for (NSString *host in hosts) {
        [rules addObject:@{@"trigger": @{@"url-filter": @".*", @"if-domain": @[[NSString stringWithFormat:@"*%@", host]]},
                           @"action": @{@"type": @"block"}}];
    }
    NSData *data = [NSJSONSerialization dataWithJSONObject:rules options:0 error:nil];
    if (!data) return;
    NSString *json = [[NSString alloc] initWithData:data encoding:NSUTF8StringEncoding];
    UACompileRules(@"UznAdblockRules_v1", json, configuration, YES);
}

static void UACompileRules(NSString *identifier, NSString *json, WKWebViewConfiguration *configuration, BOOL retry) {
    [[WKContentRuleListStore defaultStore] compileContentRuleListForIdentifier:identifier
                                                       encodedContentRuleList:json
                                                            completionHandler:^(WKContentRuleList *list, NSError *error) {
        if (!list) {
            if (error && retry) {
                [[WKContentRuleListStore defaultStore] removeContentRuleListForIdentifier:identifier completionHandler:^(NSError *unused) {
                    UACompileRules(identifier, json, configuration, NO);
                }];
            }
            return;
        }
        dispatch_async(dispatch_get_main_queue(), ^{
            [configuration.userContentController addContentRuleList:list];
        });
    }];
}

static void UASwizzleWKWebView(void) {
    Class cls = [WKWebView class];
    Method original = class_getInstanceMethod(cls, @selector(initWithFrame:configuration:));
    Method hooked = class_getInstanceMethod(cls, @selector(ua_initWithFrame:configuration:));
    if (!original || !hooked) return;
    method_exchangeImplementations(original, hooked);
}

@implementation WKWebView (UznAdblock)
- (instancetype)ua_initWithFrame:(CGRect)frame configuration:(WKWebViewConfiguration *)configuration {
    UAInstallContentBlocker(configuration);
    return [self ua_initWithFrame:frame configuration:configuration];
}
@end

#pragma mark - entry point

__attribute__((constructor)) static void UAInitialize(void) {
    @autoreleasepool {
        NSString *appVersion = [[[NSBundle mainBundle] infoDictionary] objectForKey:@"CFBundleShortVersionString"] ?: @"unknown";
        UATrace([NSString stringWithFormat:@"initializing for UZN %@", appVersion]);
        signal(SIGPIPE, SIG_IGN);

        orig_mpv_get_property_string = (UAGetPropertyStringFn)UAFindMPVSymbol("mpv_get_property_string");
        orig_mpv_free = (UAFreeFn)UAFindMPVSymbol("mpv_free");
        UATrace([NSString stringWithFormat:@"mpv get_property=%@ free=%@",
                 orig_mpv_get_property_string ? @"yes" : @"no", orig_mpv_free ? @"yes" : @"no"]);

        struct rebinding rebindings[] = {
            { "mpv_command", (void *)my_mpv_command, (void **)&orig_mpv_command },
            { "mpv_command_async", (void *)my_mpv_command_async, (void **)&orig_mpv_command_async },
            { "mpv_command_string", (void *)my_mpv_command_string, (void **)&orig_mpv_command_string },
            { "mpv_set_property_string", (void *)my_mpv_set_property_string, (void **)&orig_mpv_set_property_string },
            { "mpv_set_option_string", (void *)my_mpv_set_option_string, (void **)&orig_mpv_set_option_string },
            { "mpv_set_option", (void *)my_mpv_set_option, (void **)&orig_mpv_set_option }
        };
        int rebound = rebind_symbols(rebindings, sizeof(rebindings) / sizeof(rebindings[0]));
        UATrace([NSString stringWithFormat:@"rebind_symbols=%d cmd=%@ cmd_async=%@ cmd_string=%@ set_prop=%@ set_optstr=%@ set_opt=%@",
                 rebound,
                 orig_mpv_command ? @"yes" : @"no",
                 orig_mpv_command_async ? @"yes" : @"no",
                 orig_mpv_command_string ? @"yes" : @"no",
                 orig_mpv_set_property_string ? @"yes" : @"no",
                 orig_mpv_set_option_string ? @"yes" : @"no",
                 orig_mpv_set_option ? @"yes" : @"no"]);

        UASwizzleWKWebView();
        (void)[UAProxy shared];
    }
}
