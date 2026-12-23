/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Colouring

/-!
# The points off a graph that isotopies keep

## Main definitions

* `FurtherTheory.GraphHQFT.GGraph.fixed`: the base points and the middles of the parallel copies of
  the strata.
-/

open Set

universe v'

namespace FurtherTheory.GraphHQFT

/-- The points that isotopies keep: the base points and the middles of the parallel copies. -/
def GGraph.fixed {X : Type v'} [TopologicalSpace X] {x : X} (P : GGraph X x) :
    Set ↥P.graph.supportᶜ :=
  Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points) ∪ range P.graph.copy

end FurtherTheory.GraphHQFT
