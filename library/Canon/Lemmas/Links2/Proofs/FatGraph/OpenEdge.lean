/-
The open edges of the space of a fat graph.
-/
import Canon.Lemmas.Links2.Proofs.FatGraph.Space
import Canon.Lemmas.Surface.FatGraph.CoveringTree
import Canon.Published2.GraphRealization.OpenEdge

/-!
# The open edges of a fat graph

In the proofs the open edge of a dart is the set of the points of the space of a fat graph that lie
on the dart or on its reverse, and not at an end. It is the official open edge.

## Main results

* `Published2.Links.FatGraph.image_edge_eq_openEdge`
-/

open Set Surface.FatGraph unitInterval

namespace Published2.Links.FatGraph

open FatGraphMap (graph)

variable {G : Surface.FatGraph}

/-- **The open edges agree**, for every dart of a fat graph: the comparison of the space of the
proofs with the official geometric realization carries one to the other. -/
theorem image_edge_eq_openEdge (d : G.Dart) :
    spaceHomeomorph G '' Cover.edge d = Graph.Realization.openEdge (graph G) d := by
  have h : spaceHomeomorph G ∘ Space.mk d = Graph.Realization.edgePoint (graph G) d := rfl
  rw [Graph.Realization.openEdge, ← h, image_comp]
  refine congrArg _ (Subset.antisymm ?_ ?_)
  · intro x hx
    obtain ⟨⟨a, t⟩, rfl⟩ := Quot.exists_rep x
    obtain ⟨h1, h2⟩ := Cover.mk_mem_edge.1 hx
    have ht : t ∈ Ioo 0 1 := ⟨unitInterval.pos_iff_ne_zero.2 fun h => h2 (.inl h),
      unitInterval.lt_one_iff_ne_one.2 fun h => h2 (.inr h)⟩
    rcases h1 with rfl | rfl
    · exact ⟨t, ht, rfl⟩
    · refine ⟨σ t, ⟨unitInterval.symm_one ▸ unitInterval.symm_lt_symm.2 ht.2,
        unitInterval.symm_zero ▸ unitInterval.symm_lt_symm.2 ht.1⟩,
        (Quot.sound (.rev d (σ t))).trans ?_⟩
      rw [unitInterval.symm_symm]
  · rintro _ ⟨t, ht, rfl⟩
    exact Cover.mk_mem_edge.2 ⟨.inl rfl, not_or.2 ⟨ht.1.ne', ht.2.ne⟩⟩

end Published2.Links.FatGraph
