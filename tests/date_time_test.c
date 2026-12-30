/**
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0.
 */
#include <aws/common/date_time.h>

#include <aws/common/byte_buf.h>

#include <aws/testing/aws_test_harness.h>

static int s_test_rfc822_utc_parsing_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    const char *valid_utc_dates[] = {
        "Wed, 02 Oct 2002 08:05:09 GMT",
        "Wed, 02 Oct 2002 08:05:09 UT",
        "Wed, 02 Oct 2002 08:05:09 Z",
        "Wed, 02 Oct 2002 08:05:09 UTC",
    };

    for (size_t i = 0; i < AWS_ARRAY_SIZE(valid_utc_dates); ++i) {
        struct aws_date_time date_time;
        const char *date_str = valid_utc_dates[i];
        struct aws_byte_buf date_buf = aws_byte_buf_from_c_str(date_str);

        ASSERT_SUCCESS(aws_date_time_init_from_str(&date_time, &date_buf, AWS_DATE_FORMAT_RFC822));
        ASSERT_INT_EQUALS(AWS_DATE_DAY_OF_WEEK_WEDNESDAY, aws_date_time_day_of_week(&date_time, false));
        ASSERT_UINT_EQUALS(2, aws_date_time_month_day(&date_time, false));
        ASSERT_UINT_EQUALS(AWS_DATE_MONTH_OCTOBER, aws_date_time_month(&date_time, false));
        ASSERT_UINT_EQUALS(2002, aws_date_time_year(&date_time, false));
        ASSERT_UINT_EQUALS(8, aws_date_time_hour(&date_time, false));
        ASSERT_UINT_EQUALS(5, aws_date_time_minute(&date_time, false));
        ASSERT_UINT_EQUALS(9, aws_date_time_second(&date_time, false));

        uint8_t date_output[AWS_DATE_TIME_STR_MAX_LEN];
        AWS_ZERO_ARRAY(date_output);
        struct aws_byte_buf str_output = aws_byte_buf_from_array(date_output, sizeof(date_output));
        str_output.len = 0;
        ASSERT_SUCCESS(aws_date_time_to_utc_time_str(&date_time, AWS_DATE_FORMAT_RFC822, &str_output));

        const char *expected_long_str = "Wed, 02 Oct 2002 08:05:09 GMT";
        struct aws_byte_buf expected_long_buf = aws_byte_buf_from_c_str(expected_long_str);

        ASSERT_BIN_ARRAYS_EQUALS(expected_long_buf.buffer, expected_long_buf.len, str_output.buffer, str_output.len);

        AWS_ZERO_ARRAY(date_output);
        str_output.len = 0;
        ASSERT_SUCCESS(aws_date_time_to_utc_time_short_str(&date_time, AWS_DATE_FORMAT_RFC822, &str_output));

        const char *expected_short_str = "Wed, 02 Oct 2002";
        struct aws_byte_buf expected_short_buf = aws_byte_buf_from_c_str(expected_short_str);

        ASSERT_BIN_ARRAYS_EQUALS(expected_short_buf.buffer, expected_short_buf.len, str_output.buffer, str_output.len);
    }

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(rfc822_utc_parsing, s_test_rfc822_utc_parsing_fn)

static int s_test_rfc822_utc_parsing_auto_detect_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    struct aws_date_time date_time;
    const char *date_str = "Wed, 02 Oct 2002 08:05:09 GMT";
    struct aws_byte_buf date_buf = aws_byte_buf_from_c_str(date_str);

    ASSERT_SUCCESS(aws_date_time_init_from_str(&date_time, &date_buf, AWS_DATE_FORMAT_AUTO_DETECT));
    ASSERT_INT_EQUALS(AWS_DATE_DAY_OF_WEEK_WEDNESDAY, aws_date_time_day_of_week(&date_time, false));
    ASSERT_UINT_EQUALS(2, aws_date_time_month_day(&date_time, false));
    ASSERT_UINT_EQUALS(AWS_DATE_MONTH_OCTOBER, aws_date_time_month(&date_time, false));
    ASSERT_UINT_EQUALS(2002, aws_date_time_year(&date_time, false));
    ASSERT_UINT_EQUALS(8, aws_date_time_hour(&date_time, false));
    ASSERT_UINT_EQUALS(5, aws_date_time_minute(&date_time, false));
    ASSERT_UINT_EQUALS(9, aws_date_time_second(&date_time, false));

    uint8_t date_output[AWS_DATE_TIME_STR_MAX_LEN];
    AWS_ZERO_ARRAY(date_output);
    struct aws_byte_buf str_output = aws_byte_buf_from_array(date_output, sizeof(date_output));
    str_output.len = 0;
    ASSERT_SUCCESS(aws_date_time_to_utc_time_str(&date_time, AWS_DATE_FORMAT_RFC822, &str_output));

    ASSERT_BIN_ARRAYS_EQUALS(date_buf.buffer, date_buf.len, str_output.buffer, str_output.len);

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(rfc822_utc_parsing_auto_detect, s_test_rfc822_utc_parsing_auto_detect_fn)

static int s_test_rfc822_local_time_east_of_gmt_parsing_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    struct aws_date_time date_time;
    const char *date_str = "Wed, 02 Oct 2002 09:35:09 +0130";
    struct aws_byte_buf date_buf = aws_byte_buf_from_c_str(date_str);

    ASSERT_SUCCESS(aws_date_time_init_from_str(&date_time, &date_buf, AWS_DATE_FORMAT_RFC822));
    ASSERT_INT_EQUALS(AWS_DATE_DAY_OF_WEEK_WEDNESDAY, aws_date_time_day_of_week(&date_time, false));
    ASSERT_UINT_EQUALS(2, aws_date_time_month_day(&date_time, false));
    ASSERT_UINT_EQUALS(AWS_DATE_MONTH_OCTOBER, aws_date_time_month(&date_time, false));
    ASSERT_UINT_EQUALS(2002, aws_date_time_year(&date_time, false));
    ASSERT_UINT_EQUALS(8, aws_date_time_hour(&date_time, false));
    ASSERT_UINT_EQUALS(5, aws_date_time_minute(&date_time, false));
    ASSERT_UINT_EQUALS(9, aws_date_time_second(&date_time, false));

    uint8_t date_output[AWS_DATE_TIME_STR_MAX_LEN];
    AWS_ZERO_ARRAY(date_output);
    struct aws_byte_buf str_output = aws_byte_buf_from_array(date_output, sizeof(date_output));
    str_output.len = 0;
    ASSERT_SUCCESS(aws_date_time_to_utc_time_str(&date_time, AWS_DATE_FORMAT_RFC822, &str_output));

    const char *expected_str = "Wed, 02 Oct 2002 08:05:09 GMT";
    struct aws_byte_buf expected_buf = aws_byte_buf_from_c_str(expected_str);

    ASSERT_BIN_ARRAYS_EQUALS(expected_buf.buffer, expected_buf.len, str_output.buffer, str_output.len);

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(rfc822_local_time_east_of_gmt_parsing, s_test_rfc822_local_time_east_of_gmt_parsing_fn)

static int s_test_rfc822_local_time_west_of_gmt_parsing_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    struct aws_date_time date_time;
    const char *date_str = "Wed, 02 Oct 2002 07:05:09 -0100";
    struct aws_byte_buf date_buf = aws_byte_buf_from_c_str(date_str);

    ASSERT_SUCCESS(aws_date_time_init_from_str(&date_time, &date_buf, AWS_DATE_FORMAT_RFC822));
    ASSERT_INT_EQUALS(AWS_DATE_DAY_OF_WEEK_WEDNESDAY, aws_date_time_day_of_week(&date_time, false));
    ASSERT_UINT_EQUALS(2, aws_date_time_month_day(&date_time, false));
    ASSERT_UINT_EQUALS(AWS_DATE_MONTH_OCTOBER, aws_date_time_month(&date_time, false));
    ASSERT_UINT_EQUALS(2002, aws_date_time_year(&date_time, false));
    ASSERT_UINT_EQUALS(8, aws_date_time_hour(&date_time, false));
    ASSERT_UINT_EQUALS(5, aws_date_time_minute(&date_time, false));
    ASSERT_UINT_EQUALS(9, aws_date_time_second(&date_time, false));

    uint8_t date_output[AWS_DATE_TIME_STR_MAX_LEN];
    AWS_ZERO_ARRAY(date_output);
    struct aws_byte_buf str_output = aws_byte_buf_from_array(date_output, sizeof(date_output));
    str_output.len = 0;
    ASSERT_SUCCESS(aws_date_time_to_utc_time_str(&date_time, AWS_DATE_FORMAT_RFC822, &str_output));

    const char *expected_str = "Wed, 02 Oct 2002 08:05:09 GMT";
    struct aws_byte_buf expected_buf = aws_byte_buf_from_c_str(expected_str);

    ASSERT_BIN_ARRAYS_EQUALS(expected_buf.buffer, expected_buf.len, str_output.buffer, str_output.len);

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(rfc822_local_time_west_of_gmt_parsing, s_test_rfc822_local_time_west_of_gmt_parsing_fn)

static int s_test_rfc822_utc_two_digit_year_parsing_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    struct aws_date_time date_time;
    const char *date_str = "Wed, 02 Oct 02 08:05:09 GMT";
    struct aws_byte_buf date_buf = aws_byte_buf_from_c_str(date_str);

    ASSERT_SUCCESS(aws_date_time_init_from_str(&date_time, &date_buf, AWS_DATE_FORMAT_RFC822));
    ASSERT_INT_EQUALS(AWS_DATE_DAY_OF_WEEK_WEDNESDAY, aws_date_time_day_of_week(&date_time, false));
    ASSERT_UINT_EQUALS(2, aws_date_time_month_day(&date_time, false));
    ASSERT_UINT_EQUALS(AWS_DATE_MONTH_OCTOBER, aws_date_time_month(&date_time, false));
    ASSERT_UINT_EQUALS(2002, aws_date_time_year(&date_time, false));
    ASSERT_UINT_EQUALS(8, aws_date_time_hour(&date_time, false));
    ASSERT_UINT_EQUALS(5, aws_date_time_minute(&date_time, false));
    ASSERT_UINT_EQUALS(9, aws_date_time_second(&date_time, false));

    uint8_t date_output[AWS_DATE_TIME_STR_MAX_LEN];
    AWS_ZERO_ARRAY(date_output);
    struct aws_byte_buf str_output = aws_byte_buf_from_array(date_output, sizeof(date_output));
    str_output.len = 0;
    ASSERT_SUCCESS(aws_date_time_to_utc_time_str(&date_time, AWS_DATE_FORMAT_RFC822, &str_output));

    const char *expected_date_str = "Wed, 02 Oct 2002 08:05:09 GMT";
    struct aws_byte_buf expected_date_buf = aws_byte_buf_from_c_str(expected_date_str);
    ASSERT_BIN_ARRAYS_EQUALS(expected_date_buf.buffer, expected_date_buf.len, str_output.buffer, str_output.len);

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(rfc822_utc_two_digit_year_parsing, s_test_rfc822_utc_two_digit_year_parsing_fn)

static int s_test_rfc822_utc_no_dow_parsing_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    struct aws_date_time date_time;
    const char *date_str = "02 Oct 02 08:05:09 GMT";
    struct aws_byte_buf date_buf = aws_byte_buf_from_c_str(date_str);

    ASSERT_SUCCESS(aws_date_time_init_from_str(&date_time, &date_buf, AWS_DATE_FORMAT_RFC822));
    ASSERT_INT_EQUALS(AWS_DATE_DAY_OF_WEEK_WEDNESDAY, aws_date_time_day_of_week(&date_time, false));
    ASSERT_UINT_EQUALS(2, aws_date_time_month_day(&date_time, false));
    ASSERT_UINT_EQUALS(AWS_DATE_MONTH_OCTOBER, aws_date_time_month(&date_time, false));
    ASSERT_UINT_EQUALS(2002, aws_date_time_year(&date_time, false));
    ASSERT_UINT_EQUALS(8, aws_date_time_hour(&date_time, false));
    ASSERT_UINT_EQUALS(5, aws_date_time_minute(&date_time, false));
    ASSERT_UINT_EQUALS(9, aws_date_time_second(&date_time, false));

    uint8_t date_output[AWS_DATE_TIME_STR_MAX_LEN];
    AWS_ZERO_ARRAY(date_output);
    struct aws_byte_buf str_output = aws_byte_buf_from_array(date_output, sizeof(date_output));
    str_output.len = 0;
    ASSERT_SUCCESS(aws_date_time_to_utc_time_str(&date_time, AWS_DATE_FORMAT_RFC822, &str_output));

    const char *expected_date_str = "Wed, 02 Oct 2002 08:05:09 GMT";
    struct aws_byte_buf expected_date_buf = aws_byte_buf_from_c_str(expected_date_str);
    ASSERT_BIN_ARRAYS_EQUALS(expected_date_buf.buffer, expected_date_buf.len, str_output.buffer, str_output.len);

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(rfc822_utc_no_dow_parsing, s_test_rfc822_utc_no_dow_parsing_fn)

static int s_test_rfc822_utc_dos_prevented_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    struct aws_date_time date_time;
    const char *date_str = "Weddkasdiweijbnawei8eriojngsdgasdgsdf1gasd8asdgfasdfgsdikweisdfksdnsdksdklas"
                           "dfsdklasdfdfsdfsdfsdfsadfasdafsdfgjjfgghdfgsdfsfsdfsdfasdfsdfasdfsdfasdfsdf";
    struct aws_byte_buf date_buf = aws_byte_buf_from_c_str(date_str);

    ASSERT_ERROR(
        AWS_ERROR_OVERFLOW_DETECTED, aws_date_time_init_from_str(&date_time, &date_buf, AWS_DATE_FORMAT_RFC822));

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(rfc822_utc_dos_prevented, s_test_rfc822_utc_dos_prevented_fn)

static int s_test_rfc822_invalid_format_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    struct aws_date_time date_time;
    const char *date_str = "Wed, 02 Oct 2002";
    struct aws_byte_buf date_buf = aws_byte_buf_from_c_str(date_str);

    ASSERT_ERROR(
        AWS_ERROR_INVALID_DATE_STR, aws_date_time_init_from_str(&date_time, &date_buf, AWS_DATE_FORMAT_RFC822));

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(rfc822_invalid_format, s_test_rfc822_invalid_format_fn)

static int s_test_rfc822_invalid_tz_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    struct aws_date_time date_time;
    const char *date_str = "Wed, 02 Oct 2002 08:05:09 DST";
    struct aws_byte_buf date_buf = aws_byte_buf_from_c_str(date_str);

    ASSERT_ERROR(
        AWS_ERROR_INVALID_DATE_STR, aws_date_time_init_from_str(&date_time, &date_buf, AWS_DATE_FORMAT_RFC822));

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(rfc822_invalid_tz, s_test_rfc822_invalid_tz_fn)

static int s_test_rfc822_invalid_auto_format_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    struct aws_date_time date_time;
    const char *date_str = "Wed, 02 Oct 2002";
    struct aws_byte_buf date_buf = aws_byte_buf_from_c_str(date_str);

    ASSERT_ERROR(
        AWS_ERROR_INVALID_DATE_STR, aws_date_time_init_from_str(&date_time, &date_buf, AWS_DATE_FORMAT_AUTO_DETECT));

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(rfc822_invalid_auto_format, s_test_rfc822_invalid_auto_format_fn)

static int s_test_iso8601_parsing_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    /* array of {"date", "description"} */
    const char *valid_dates[][2] = {
        {"2002-10-02T08:05:09.000Z", "extended format"},
        {"2002-10-02t08:05:09.000z", "lowercase T and Z"},
        {"2002-10-02 08:05:09Z", "space instead of T"}, /*allowed per NOTE in RFC3339#section-5.6 */
        {"2002-10-02T08:05:09+00:00", "offset instead of Z"},
        {"2002-10-01T19:31:09-12:34", "western offset"},
        {"2002-10-02T20:39:09+12:34", "eastern offset"},
        {"2002-10-02T08:05:09.000+00:00", "fractional seconds and offset"},
        {"20021002T080509.000Z", "basic format"},
        {"20021002T203909+1234", "basic format with fractional seconds"},
        {"2002-10-02T080509.000Z", "weird mix of extended date but basic time"},
        {"20021002T08:05:09.000Z", "weird mix of basic date but extended time"},
        {"2002-10-02T20:39:09+1234", "weird mix of extended date and time but basic fractional seconds"},
    };

    for (size_t i = 0; i < AWS_ARRAY_SIZE(valid_dates); ++i) {
        const char *date_str = valid_dates[i][0];
        const char *description = valid_dates[i][1];
        printf("checking date[%zu] \"%s\" (%s)\n", i, date_str, description);

        struct aws_date_time date_time;
        struct aws_byte_buf date_buf = aws_byte_buf_from_c_str(date_str);

        ASSERT_SUCCESS(aws_date_time_init_from_str(&date_time, &date_buf, AWS_DATE_FORMAT_ISO_8601));
        ASSERT_INT_EQUALS(AWS_DATE_DAY_OF_WEEK_WEDNESDAY, aws_date_time_day_of_week(&date_time, false));
        ASSERT_UINT_EQUALS(2, aws_date_time_month_day(&date_time, false));
        ASSERT_UINT_EQUALS(AWS_DATE_MONTH_OCTOBER, aws_date_time_month(&date_time, false));
        ASSERT_UINT_EQUALS(2002, aws_date_time_year(&date_time, false));
        ASSERT_UINT_EQUALS(8, aws_date_time_hour(&date_time, false));
        ASSERT_UINT_EQUALS(5, aws_date_time_minute(&date_time, false));
        ASSERT_UINT_EQUALS(9, aws_date_time_second(&date_time, false));

        uint8_t date_output[AWS_DATE_TIME_STR_MAX_LEN];
        AWS_ZERO_ARRAY(date_output);
        struct aws_byte_buf str_output = aws_byte_buf_from_array(date_output, sizeof(date_output));
        str_output.len = 0;
        ASSERT_SUCCESS(aws_date_time_to_utc_time_str(&date_time, AWS_DATE_FORMAT_ISO_8601, &str_output));

        const char *expected_date_str = "2002-10-02T08:05:09Z";
        struct aws_byte_buf expected_date_buf = aws_byte_buf_from_c_str(expected_date_str);
        ASSERT_BIN_ARRAYS_EQUALS(expected_date_buf.buffer, expected_date_buf.len, str_output.buffer, str_output.len);

        AWS_ZERO_ARRAY(date_output);
        str_output.len = 0;
        ASSERT_SUCCESS(aws_date_time_to_utc_time_short_str(&date_time, AWS_DATE_FORMAT_ISO_8601, &str_output));

        const char *expected_short_str = "2002-10-02";
        struct aws_byte_buf expected_short_buf = aws_byte_buf_from_c_str(expected_short_str);

        ASSERT_BIN_ARRAYS_EQUALS(expected_short_buf.buffer, expected_short_buf.len, str_output.buffer, str_output.len);
    }
    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(iso8601_parsing, s_test_iso8601_parsing_fn)

static int s_test_iso8601_basic_utc_parsing_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    struct aws_date_time date_time;
    const char *date_str = "20021002T080509.000Z";
    struct aws_byte_buf date_buf = aws_byte_buf_from_c_str(date_str);

    ASSERT_SUCCESS(aws_date_time_init_from_str(&date_time, &date_buf, AWS_DATE_FORMAT_ISO_8601_BASIC));
    ASSERT_INT_EQUALS(AWS_DATE_DAY_OF_WEEK_WEDNESDAY, aws_date_time_day_of_week(&date_time, false));
    ASSERT_UINT_EQUALS(2, aws_date_time_month_day(&date_time, false));
    ASSERT_UINT_EQUALS(AWS_DATE_MONTH_OCTOBER, aws_date_time_month(&date_time, false));
    ASSERT_UINT_EQUALS(2002, aws_date_time_year(&date_time, false));
    ASSERT_UINT_EQUALS(8, aws_date_time_hour(&date_time, false));
    ASSERT_UINT_EQUALS(5, aws_date_time_minute(&date_time, false));
    ASSERT_UINT_EQUALS(9, aws_date_time_second(&date_time, false));

    uint8_t date_output[AWS_DATE_TIME_STR_MAX_LEN];
    AWS_ZERO_ARRAY(date_output);
    struct aws_byte_buf str_output = aws_byte_buf_from_array(date_output, sizeof(date_output));
    str_output.len = 0;
    ASSERT_SUCCESS(aws_date_time_to_utc_time_str(&date_time, AWS_DATE_FORMAT_ISO_8601_BASIC, &str_output));

    const char *expected_date_str = "20021002T080509Z";
    struct aws_byte_buf expected_date_buf = aws_byte_buf_from_c_str(expected_date_str);
    ASSERT_BIN_ARRAYS_EQUALS(expected_date_buf.buffer, expected_date_buf.len, str_output.buffer, str_output.len);

    AWS_ZERO_ARRAY(date_output);
    str_output.len = 0;
    ASSERT_SUCCESS(aws_date_time_to_utc_time_short_str(&date_time, AWS_DATE_FORMAT_ISO_8601_BASIC, &str_output));

    const char *expected_short_str = "20021002";
    struct aws_byte_buf expected_short_buf = aws_byte_buf_from_c_str(expected_short_str);

    ASSERT_BIN_ARRAYS_EQUALS(expected_short_buf.buffer, expected_short_buf.len, str_output.buffer, str_output.len);
    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(iso8601_basic_utc_parsing, s_test_iso8601_basic_utc_parsing_fn)

static int s_test_iso8601_utc_parsing_auto_detect_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    struct aws_date_time date_time;
    const char *date_str = "2002-10-02T08:05:09.000Z";
    struct aws_byte_buf date_buf = aws_byte_buf_from_c_str(date_str);

    ASSERT_SUCCESS(aws_date_time_init_from_str(&date_time, &date_buf, AWS_DATE_FORMAT_AUTO_DETECT));
    ASSERT_INT_EQUALS(AWS_DATE_DAY_OF_WEEK_WEDNESDAY, aws_date_time_day_of_week(&date_time, false));
    ASSERT_UINT_EQUALS(2, aws_date_time_month_day(&date_time, false));
    ASSERT_UINT_EQUALS(AWS_DATE_MONTH_OCTOBER, aws_date_time_month(&date_time, false));
    ASSERT_UINT_EQUALS(2002, aws_date_time_year(&date_time, false));
    ASSERT_UINT_EQUALS(8, aws_date_time_hour(&date_time, false));
    ASSERT_UINT_EQUALS(5, aws_date_time_minute(&date_time, false));
    ASSERT_UINT_EQUALS(9, aws_date_time_second(&date_time, false));

    uint8_t date_output[AWS_DATE_TIME_STR_MAX_LEN];
    AWS_ZERO_ARRAY(date_output);
    struct aws_byte_buf str_output = aws_byte_buf_from_array(date_output, sizeof(date_output));
    str_output.len = 0;
    ASSERT_SUCCESS(aws_date_time_to_utc_time_str(&date_time, AWS_DATE_FORMAT_ISO_8601, &str_output));

    const char *expected_date_str = "2002-10-02T08:05:09Z";
    struct aws_byte_buf expected_date_buf = aws_byte_buf_from_c_str(expected_date_str);
    ASSERT_BIN_ARRAYS_EQUALS(expected_date_buf.buffer, expected_date_buf.len, str_output.buffer, str_output.len);

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(iso8601_utc_parsing_auto_detect, s_test_iso8601_utc_parsing_auto_detect_fn)

static int s_test_iso8601_basic_utc_parsing_auto_detect_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    struct aws_date_time date_time;
    const char *date_str = "20021002T080509,000Z";
    struct aws_byte_buf date_buf = aws_byte_buf_from_c_str(date_str);

    ASSERT_SUCCESS(aws_date_time_init_from_str(&date_time, &date_buf, AWS_DATE_FORMAT_AUTO_DETECT));
    ASSERT_INT_EQUALS(AWS_DATE_DAY_OF_WEEK_WEDNESDAY, aws_date_time_day_of_week(&date_time, false));
    ASSERT_UINT_EQUALS(2, aws_date_time_month_day(&date_time, false));
    ASSERT_UINT_EQUALS(AWS_DATE_MONTH_OCTOBER, aws_date_time_month(&date_time, false));
    ASSERT_UINT_EQUALS(2002, aws_date_time_year(&date_time, false));
    ASSERT_UINT_EQUALS(8, aws_date_time_hour(&date_time, false));
    ASSERT_UINT_EQUALS(5, aws_date_time_minute(&date_time, false));
    ASSERT_UINT_EQUALS(9, aws_date_time_second(&date_time, false));

    uint8_t date_output[AWS_DATE_TIME_STR_MAX_LEN];
    AWS_ZERO_ARRAY(date_output);
    struct aws_byte_buf str_output = aws_byte_buf_from_array(date_output, sizeof(date_output));
    str_output.len = 0;
    ASSERT_SUCCESS(aws_date_time_to_utc_time_str(&date_time, AWS_DATE_FORMAT_ISO_8601_BASIC, &str_output));

    const char *expected_date_str = "20021002T080509Z";
    struct aws_byte_buf expected_date_buf = aws_byte_buf_from_c_str(expected_date_str);
    ASSERT_BIN_ARRAYS_EQUALS(expected_date_buf.buffer, expected_date_buf.len, str_output.buffer, str_output.len);

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(iso8601_basic_utc_parsing_auto_detect, s_test_iso8601_basic_utc_parsing_auto_detect_fn)

static int s_test_iso8601_date_only_parsing_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    struct aws_date_time date_time;
    const char *date_str = "2002-10-02";
    struct aws_byte_buf date_buf = aws_byte_buf_from_c_str(date_str);

    ASSERT_SUCCESS(aws_date_time_init_from_str(&date_time, &date_buf, AWS_DATE_FORMAT_ISO_8601));
    ASSERT_INT_EQUALS(AWS_DATE_DAY_OF_WEEK_WEDNESDAY, aws_date_time_day_of_week(&date_time, false));
    ASSERT_UINT_EQUALS(2, aws_date_time_month_day(&date_time, false));
    ASSERT_UINT_EQUALS(AWS_DATE_MONTH_OCTOBER, aws_date_time_month(&date_time, false));
    ASSERT_UINT_EQUALS(2002, aws_date_time_year(&date_time, false));
    ASSERT_UINT_EQUALS(0, aws_date_time_hour(&date_time, false));
    ASSERT_UINT_EQUALS(0, aws_date_time_minute(&date_time, false));
    ASSERT_UINT_EQUALS(0, aws_date_time_second(&date_time, false));

    uint8_t date_output[AWS_DATE_TIME_STR_MAX_LEN];
    AWS_ZERO_ARRAY(date_output);
    struct aws_byte_buf str_output = aws_byte_buf_from_array(date_output, sizeof(date_output));
    str_output.len = 0;
    ASSERT_SUCCESS(aws_date_time_to_utc_time_str(&date_time, AWS_DATE_FORMAT_ISO_8601, &str_output));

    const char *expected_date_str = "2002-10-02T00:00:00Z";
    struct aws_byte_buf expected_date_buf = aws_byte_buf_from_c_str(expected_date_str);
    ASSERT_BIN_ARRAYS_EQUALS(expected_date_buf.buffer, expected_date_buf.len, str_output.buffer, str_output.len);

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(iso8601_date_only_parsing, s_test_iso8601_date_only_parsing_fn)

static int s_test_iso8601_basic_date_only_parsing_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    struct aws_date_time date_time;
    const char *date_str = "20021002";
    struct aws_byte_buf date_buf = aws_byte_buf_from_c_str(date_str);

    ASSERT_SUCCESS(aws_date_time_init_from_str(&date_time, &date_buf, AWS_DATE_FORMAT_ISO_8601_BASIC));
    ASSERT_INT_EQUALS(AWS_DATE_DAY_OF_WEEK_WEDNESDAY, aws_date_time_day_of_week(&date_time, false));
    ASSERT_UINT_EQUALS(2, aws_date_time_month_day(&date_time, false));
    ASSERT_UINT_EQUALS(AWS_DATE_MONTH_OCTOBER, aws_date_time_month(&date_time, false));
    ASSERT_UINT_EQUALS(2002, aws_date_time_year(&date_time, false));
    ASSERT_UINT_EQUALS(0, aws_date_time_hour(&date_time, false));
    ASSERT_UINT_EQUALS(0, aws_date_time_minute(&date_time, false));
    ASSERT_UINT_EQUALS(0, aws_date_time_second(&date_time, false));

    uint8_t date_output[AWS_DATE_TIME_STR_MAX_LEN];
    AWS_ZERO_ARRAY(date_output);
    struct aws_byte_buf str_output = aws_byte_buf_from_array(date_output, sizeof(date_output));
    str_output.len = 0;
    ASSERT_SUCCESS(aws_date_time_to_utc_time_str(&date_time, AWS_DATE_FORMAT_ISO_8601_BASIC, &str_output));

    const char *expected_date_str = "20021002T000000Z";
    struct aws_byte_buf expected_date_buf = aws_byte_buf_from_c_str(expected_date_str);
    ASSERT_BIN_ARRAYS_EQUALS(expected_date_buf.buffer, expected_date_buf.len, str_output.buffer, str_output.len);

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(iso8601_basic_date_only_parsing, s_test_iso8601_basic_date_only_parsing_fn)

static int s_test_iso8601_utc_dos_prevented_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    struct aws_date_time date_time;
    const char *date_str = "Weddkasdiweijbnawei8eriojngsdgasdgsdf1gasd8asdgfasdfgsdikweisdfksdnsdksdklas"
                           "dfsdklasdfdfsdfsdfsdfsadfasdafsdfgjjfgghdfgsdfsfsdfsdfasdfsdfasdfsdfasdfsdf";
    struct aws_byte_buf date_buf = aws_byte_buf_from_c_str(date_str);

    ASSERT_ERROR(
        AWS_ERROR_OVERFLOW_DETECTED, aws_date_time_init_from_str(&date_time, &date_buf, AWS_DATE_FORMAT_ISO_8601));

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(iso8601_utc_dos_prevented, s_test_iso8601_utc_dos_prevented_fn)

static int s_test_iso8601_invalid_format_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    struct aws_date_time date_time;
    const char *date_str = "2002-10-02T";
    struct aws_byte_buf date_buf = aws_byte_buf_from_c_str(date_str);

    ASSERT_ERROR(
        AWS_ERROR_INVALID_DATE_STR, aws_date_time_init_from_str(&date_time, &date_buf, AWS_DATE_FORMAT_ISO_8601));

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(iso8601_invalid_format, s_test_iso8601_invalid_format_fn)

static int s_test_iso8601_invalid_auto_format_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    struct aws_date_time date_time;
    const char *date_str = "2002-10-02T";
    struct aws_byte_buf date_buf = aws_byte_buf_from_c_str(date_str);

    ASSERT_ERROR(
        AWS_ERROR_INVALID_DATE_STR, aws_date_time_init_from_str(&date_time, &date_buf, AWS_DATE_FORMAT_AUTO_DETECT));

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(iso8601_invalid_auto_format, s_test_iso8601_invalid_auto_format_fn)

static int s_test_iso8601_trailing_characters_rejected_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    const char *invalid_dates[] = {
        "2020-01-01T00:00:00Zgarbage",
        "2020-01-01T00:00:00Z ",
        "2020-01-01T00:00:00.123Zx",
        "2020-01-01T00:00:00+01:00junk",
        "2020-01-01T00:00:00-0100x",
        "20200101T000000Z1",
    };

    for (size_t i = 0; i < AWS_ARRAY_SIZE(invalid_dates); ++i) {
        struct aws_date_time date_time;
        struct aws_byte_cursor date_cur = aws_byte_cursor_from_c_str(invalid_dates[i]);
        ASSERT_ERROR(
            AWS_ERROR_INVALID_DATE_STR,
            aws_date_time_init_from_str_cursor(&date_time, &date_cur, AWS_DATE_FORMAT_ISO_8601),
            "%s",
            invalid_dates[i]);
        ASSERT_ERROR(
            AWS_ERROR_INVALID_DATE_STR,
            aws_date_time_init_from_str_cursor(&date_time, &date_cur, AWS_DATE_FORMAT_AUTO_DETECT),
            "%s",
            invalid_dates[i]);
    }

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(iso8601_trailing_characters_rejected, s_test_iso8601_trailing_characters_rejected_fn)

static int s_test_iso8601_out_of_range_fields_rejected_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    const char *invalid_dates[] = {
        "2021-02-29T00:00:00Z",
        "1900-02-29T00:00:00Z",
        "2021-02-29",
        "2020-00-01T00:00:00Z",
        "2020-13-01T00:00:00Z",
        "2020-01-00T00:00:00Z",
        "2020-01-32T00:00:00Z",
        "2020-04-31",
        "2020-01-01T24:30:00Z",
        "2020-01-01T23:60:00Z",
        "2020-01-01T23:99:99Z",
        "2020-01-01T23:59:61Z",
        "2020-01-01T00:00:00+24:00",
        "2020-01-01T00:00:00+99:99",
        "2020-01-01T00:00:00-05:60",
        "20210229T000000Z",
    };

    for (size_t i = 0; i < AWS_ARRAY_SIZE(invalid_dates); ++i) {
        struct aws_date_time date_time;
        struct aws_byte_cursor date_cur = aws_byte_cursor_from_c_str(invalid_dates[i]);
        ASSERT_ERROR(
            AWS_ERROR_INVALID_DATE_STR,
            aws_date_time_init_from_str_cursor(&date_time, &date_cur, AWS_DATE_FORMAT_ISO_8601),
            "%s",
            invalid_dates[i]);
    }

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(iso8601_out_of_range_fields_rejected, s_test_iso8601_out_of_range_fields_rejected_fn)

static int s_test_iso8601_edge_values_parsing_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    struct {
        const char *date_str;
        uint64_t epoch_secs;
    } valid_dates[] = {
        {"2020-02-29", 1582934400},
        {"2000-02-29T12:00:00Z", 951825600},
        /* leap second, aws_timegm() carries it into the next minute */
        {"2016-12-31T23:59:60Z", 1483228800},
        {"20201231T235959Z", 1609459199},
        {"2020-12-31 23:59:59.999z", 1609459199},
        {"2020-12-31T23:59:59-23:59", 1609545539},
        {"2020-06-15T08:30:00+0530", 1592190000},
    };

    for (size_t i = 0; i < AWS_ARRAY_SIZE(valid_dates); ++i) {
        struct aws_date_time date_time;
        struct aws_byte_cursor date_cur = aws_byte_cursor_from_c_str(valid_dates[i].date_str);
        ASSERT_SUCCESS(
            aws_date_time_init_from_str_cursor(&date_time, &date_cur, AWS_DATE_FORMAT_ISO_8601),
            "%s",
            valid_dates[i].date_str);
        ASSERT_UINT_EQUALS(
            valid_dates[i].epoch_secs,
            (uint64_t)aws_date_time_as_epoch_secs(&date_time),
            "%s",
            valid_dates[i].date_str);
    }

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(iso8601_edge_values_parsing, s_test_iso8601_edge_values_parsing_fn)

static int s_test_unix_epoch_parsing_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    struct aws_date_time date_time;

    /* Test milliseconds are zeroed out. */
    aws_date_time_init_epoch_secs(&date_time, 1033545909.0);
    ASSERT_INT_EQUALS(AWS_DATE_DAY_OF_WEEK_WEDNESDAY, aws_date_time_day_of_week(&date_time, false));
    ASSERT_UINT_EQUALS(2, aws_date_time_month_day(&date_time, false));
    ASSERT_UINT_EQUALS(AWS_DATE_MONTH_OCTOBER, aws_date_time_month(&date_time, false));
    ASSERT_UINT_EQUALS(2002, aws_date_time_year(&date_time, false));
    ASSERT_UINT_EQUALS(8, aws_date_time_hour(&date_time, false));
    ASSERT_UINT_EQUALS(5, aws_date_time_minute(&date_time, false));
    ASSERT_UINT_EQUALS(9, aws_date_time_second(&date_time, false));
    ASSERT_UINT_EQUALS(0U, date_time.milliseconds);

    /* Test milliseconds of `date_time` match the milliseconds from decimal portion of the input, double timestamp. */
    aws_date_time_init_epoch_secs(&date_time, 1033545909.50542123);
    ASSERT_INT_EQUALS(AWS_DATE_DAY_OF_WEEK_WEDNESDAY, aws_date_time_day_of_week(&date_time, false));
    ASSERT_UINT_EQUALS(2, aws_date_time_month_day(&date_time, false));
    ASSERT_UINT_EQUALS(AWS_DATE_MONTH_OCTOBER, aws_date_time_month(&date_time, false));
    ASSERT_UINT_EQUALS(2002, aws_date_time_year(&date_time, false));
    ASSERT_UINT_EQUALS(8, aws_date_time_hour(&date_time, false));
    ASSERT_UINT_EQUALS(5, aws_date_time_minute(&date_time, false));
    ASSERT_UINT_EQUALS(9, aws_date_time_second(&date_time, false));
    ASSERT_UINT_EQUALS(505U, date_time.milliseconds);

    uint8_t date_output[AWS_DATE_TIME_STR_MAX_LEN];
    AWS_ZERO_ARRAY(date_output);
    struct aws_byte_buf str_output = aws_byte_buf_from_array(date_output, sizeof(date_output));
    str_output.len = 0;
    ASSERT_SUCCESS(aws_date_time_to_utc_time_str(&date_time, AWS_DATE_FORMAT_ISO_8601, &str_output));

    const char *expected_date_str = "2002-10-02T08:05:09Z";
    struct aws_byte_buf expected_date_buf = aws_byte_buf_from_c_str(expected_date_str);
    ASSERT_BIN_ARRAYS_EQUALS(expected_date_buf.buffer, expected_date_buf.len, str_output.buffer, str_output.len);

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(unix_epoch_parsing, s_test_unix_epoch_parsing_fn)

static int s_test_millis_parsing_fn(struct aws_allocator *allocator, void *ctx) {
    (void)allocator;
    (void)ctx;

    struct aws_date_time date_time;

    /* Test milliseconds are zeroed. */
    aws_date_time_init_epoch_millis(&date_time, 1033545909000);
    ASSERT_INT_EQUALS(AWS_DATE_DAY_OF_WEEK_WEDNESDAY, aws_date_time_day_of_week(&date_time, false));
    ASSERT_UINT_EQUALS(2, aws_date_time_month_day(&date_time, false));
    ASSERT_UINT_EQUALS(AWS_DATE_MONTH_OCTOBER, aws_date_time_month(&date_time, false));
    ASSERT_UINT_EQUALS(2002, aws_date_time_year(&date_time, false));
    ASSERT_UINT_EQUALS(8, aws_date_time_hour(&date_time, false));
    ASSERT_UINT_EQUALS(5, aws_date_time_minute(&date_time, false));
    ASSERT_UINT_EQUALS(9, aws_date_time_second(&date_time, false));
    ASSERT_UINT_EQUALS(0U, date_time.milliseconds);

    /* Test milliseconds of `date_time` match the milliseconds from the 64-bit timestamp parameter. */
    aws_date_time_init_epoch_millis(&date_time, 1033545909619);
    ASSERT_INT_EQUALS(AWS_DATE_DAY_OF_WEEK_WEDNESDAY, aws_date_time_day_of_week(&date_time, false));
    ASSERT_UINT_EQUALS(2, aws_date_time_month_day(&date_time, false));
    ASSERT_UINT_EQUALS(AWS_DATE_MONTH_OCTOBER, aws_date_time_month(&date_time, false));
    ASSERT_UINT_EQUALS(2002, aws_date_time_year(&date_time, false));
    ASSERT_UINT_EQUALS(8, aws_date_time_hour(&date_time, false));
    ASSERT_UINT_EQUALS(5, aws_date_time_minute(&date_time, false));
    ASSERT_UINT_EQUALS(9, aws_date_time_second(&date_time, false));
    ASSERT_UINT_EQUALS(619U, date_time.milliseconds);

    uint8_t date_output[AWS_DATE_TIME_STR_MAX_LEN];
    AWS_ZERO_ARRAY(date_output);
    struct aws_byte_buf str_output = aws_byte_buf_from_array(date_output, sizeof(date_output));
    str_output.len = 0;
    ASSERT_SUCCESS(aws_date_time_to_utc_time_str(&date_time, AWS_DATE_FORMAT_ISO_8601, &str_output));

    const char *expected_date_str = "2002-10-02T08:05:09Z";
    struct aws_byte_buf expected_date_buf = aws_byte_buf_from_c_str(expected_date_str);
    ASSERT_BIN_ARRAYS_EQUALS(expected_date_buf.buffer, expected_date_buf.len, str_output.buffer, str_output.len);

    return AWS_OP_SUCCESS;
}

AWS_TEST_CASE(millis_parsing, s_test_millis_parsing_fn)
