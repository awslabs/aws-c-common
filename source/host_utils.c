/**
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0.
 */
#include <aws/common/host_utils.h>
#include <aws/common/string.h>

static bool s_is_ipv6_char(uint8_t value) {
    return aws_isxdigit(value) || value == ':';
}

/*
 * IPv4 format: exactly 4 decimal octets separated by dots, each 1-3 digits with a value of 0-255, and nothing else in
 * the cursor. Leading zeros within an octet are accepted, as before.
 * This is a byte loop rather than sscanf, because sscanf's %hu skips leading whitespace and accepts a sign.
 */
bool aws_host_utils_is_ipv4(struct aws_byte_cursor host) {
    size_t octet_count = 0;
    size_t i = 0;

    while (octet_count < 4) {
        if (octet_count > 0) {
            if (i >= host.len || host.ptr[i] != '.') {
                return false;
            }
            ++i;
        }

        size_t digit_count = 0;
        uint32_t value = 0;
        while (i < host.len && aws_isdigit(host.ptr[i])) {
            if (++digit_count > 3) {
                return false;
            }
            value = value * 10 + (uint32_t)(host.ptr[i] - '0');
            ++i;
        }

        if (digit_count == 0 || value > 255) {
            return false;
        }
        ++octet_count;
    }

    /* The whole cursor must be used up. */
    return i == host.len;
}

/* actual encoding is %25, but % is omitted for simplicity, since split removes it */
static struct aws_byte_cursor s_percent_uri_enc = AWS_BYTE_CUR_INIT_FROM_STRING_LITERAL("25");
/*
 * IPv6 format:
 * 8 groups of 4 hex chars separated by colons (:)
 * leading 0s in each group can be skipped
 * 2 or more consecutive zero groups can be replaced by double colon (::),
 *     but only once.
 * ipv6 literal can be scoped by to zone by appending % followed by zone name
 * ( does not look like there is length reqs on zone name length. this
 * implementation enforces that its > 1 )
 * ipv6 can be embedded in url, in which case % must be uri encoded as %25.
 * Implementation is fairly trivial and just iterates through the string
 * keeping track of the spec above.
 * Note: there is no single rfc for IPv6 address - base format defined in RFC 5952,
 * zoneId and uri extensions defined in RFC 6874 and RFC 3986
 */
bool aws_host_utils_is_ipv6(struct aws_byte_cursor host, bool is_uri_encoded) {
    if (host.len == 0) {
        return false;
    }

    struct aws_byte_cursor substr = {0};
    /* first split is required ipv6 part */
    bool is_split = aws_byte_cursor_next_split(&host, '%', &substr);
    AWS_ASSERT(is_split); /* function is guaranteed to return at least one split */

    if (!is_split || substr.len < 2 || substr.len > 39 || !aws_byte_cursor_satisfies_pred(&substr, s_is_ipv6_char)) {
        return false;
    }

    if ((substr.ptr[0] == ':' && substr.ptr[1] != ':') ||                           /* no single colon at start */
        (substr.ptr[substr.len - 1] == ':' && substr.ptr[substr.len - 2] != ':')) { /* no single colon at end */
        return false;
    }

    uint8_t group_count = 1; /* string itself is the first group and then every new : we encounter is new group */
    uint8_t explicit_group_count = 0; /* groups that contain at least one digit */
    uint8_t digit_count = 0;
    bool has_double_colon = false;

    for (size_t i = 0; i < substr.len; ++i) {
        if (substr.ptr[i] == ':') {
            ++group_count;
            digit_count = 0;

            if (i > 0 && substr.ptr[i - 1] == ':') {
                if (has_double_colon) { /* one double colon max */
                    return false;
                }
                has_double_colon = true;
                --group_count; /* avoid double counting groups */
            }
        } else {
            if (digit_count == 0) {
                ++explicit_group_count;
            }
            ++digit_count;
        }

        if (digit_count > 4 || /* too many digits in group */
            group_count > 8) { /* too many groups */
            return false;
        }
    }

    /* second split is optional zone part */
    if (aws_byte_cursor_next_split(&host, '%', &substr)) {
        if ((is_uri_encoded &&
             (substr.len < 3 ||
              !aws_byte_cursor_starts_with(&substr, &s_percent_uri_enc))) || /* encoding for % + 1 extra char */
            (!is_uri_encoded && substr.len == 0) ||                          /* at least 1 char */
            !aws_byte_cursor_satisfies_pred(&substr, aws_isalnum)) {
            return false;
        }
    }

    /* "::" stands for at least one group of zeros, so with it there can be at most 7 explicit groups. */
    return has_double_colon ? explicit_group_count <= 7 : group_count == 8;
}
