/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Bend
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Support
import Canon.FurtherTheorems.GraphHQFT.Plexus

/-!
# The ways in a coupon

* `FurtherTheory.GraphHQFT.RibbonGraph.Leg.way_eq`: the way from the middle of a coupon to an arc is
  the segment, bent.
-/

open Set
open FurtherTheorems.GraphHQFT.Slide

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- The way to an arc is the bent **segment**. -/
theorem Leg.way_eq (l : Γ.Leg) : l.way = bend '' segment ℝ mid (spot (Γ.ports l.1) l.2) :=
  (bend_image_segment (Ioo_subset_Icc_self (Γ.ports_mem l.1 l.2))).symm

end FurtherTheory.GraphHQFT.RibbonGraph
