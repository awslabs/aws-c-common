# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0.

###########
UNWINDSET +=

CBMCFLAGS +=

# CBMC's default SAT solver can take minutes to hours on this proof's coverage job.
# These are the defaults from Makefile.common, plus the CaDiCaL solver.
COVERFLAGS = --no-standard-checks --malloc-may-fail --malloc-fail-null --sat-solver cadical

PROOF_UID = aws_ring_buffer_buf_belongs_to_pool
HARNESS_ENTRY = $(PROOF_UID)_harness
HARNESS_FILE = $(PROOFDIR)/$(HARNESS_ENTRY).c

PROOF_SOURCES += $(HARNESS_FILE)
PROOF_SOURCES += $(PROOF_SOURCE)/make_common_data_structures.c
PROJECT_SOURCES += $(SRCDIR)/source/allocator.c
PROOF_SOURCES += $(PROOF_SOURCE)/utils.c

PROOF_SOURCES += $(PROOF_STUB)/error.c

PROJECT_SOURCES += $(SRCDIR)/source/byte_buf.c
PROJECT_SOURCES += $(SRCDIR)/source/ring_buffer.c
PROJECT_SOURCES += $(SRCDIR)/source/common.c

###########

include ../Makefile.common
