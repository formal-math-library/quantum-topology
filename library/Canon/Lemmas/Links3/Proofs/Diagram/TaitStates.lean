import Canon.Lemmas.Links3.Proofs.Diagram.TaitGraph
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TaitGraph
import Canon.Published3.LinkDiagram.ComplementaryColouring
import Canon.Published3.LinkDiagram.SubgraphState

/-!
# Complementary shadings and the states of the subgraphs of a Tait graph

The shadings of a planar code `Canon.UnorientedDiagram` are the checkerboard colourings of the
official code `Diagram.PD.ofUnoriented`. The two codes exchange the colours in the same way, and
they give the same Kauffman state to a set of edges of the Tait graph.

## Main results

* `Published3.Links.TaitGraph.shadingEquiv_swap`: the complementary colourings agree.
* `Published3.Links.TaitGraph.subgraphState_shadingEquiv`: the states of sets of edges agree.
-/

namespace Published3.Links.TaitGraph

open Diagram.PD LinkDiagram

variable {D : Canon.UnorientedDiagram} (h : D.IsPlanar) (s : D.Shading)

/-- **Complementary colourings agree**: exchanging the shaded and the unshaded regions is exchanging
the two colours. -/
theorem shadingEquiv_swap :
    shadingEquiv h s.swap = complementaryColouring (shadingEquiv h s) :=
  rfl

/-- The joining state of a set of edges has the `B`-smoothing at the negative edges in the set and
at the positive edges outside it. -/
theorem mem_joiningState_iff (S : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) :
    c ∈ s.joiningState S ↔ (s.IsPositiveEdge c ↔ c ∉ S) := by
  rw [Canon.UnorientedDiagram.Shading.joiningState, Finset.mem_filter_univ,
    Canon.UnorientedDiagram.Shading.IsPositiveEdge, ← Bool.not_eq_true]
  tauto

/-- **States of sets of edges agree**: the state of a set of edges of the Tait graph has the
`B`-smoothing exactly at the crossings of the joining state. -/
theorem subgraphState_shadingEquiv (S : Finset (Fin D.numCrossings)) :
    subgraphState (ofUnoriented D h) (shadingEquiv h s).1 S =
      fun c => decide (c ∈ s.joiningState S) :=
  funext fun c => decide_eq_decide.2 ((iff_congr (isPositiveEdge_iff h s c).symm Iff.rfl).trans
    (mem_joiningState_iff s S c).symm)

end Published3.Links.TaitGraph
