/-
The subgraphs of fat graphs that can be contracted, in the proofs and in the official sense.
-/
import Canon.Lemmas.Links2.Proofs.GraphMap.FatGraph
import Canon.Lemmas.Surface.FatGraph.Contract.Forest
import Canon.Published2.FatGraphMoves.Subgraph

/-!
# Subgraphs that can be contracted

In the proofs on mapping classes a subgraph of a fat graph is a set of darts, and it can be
contracted when no reduced path in it is closed or joins two marked vertices.  The official notion
speaks of the components of the subgraph.

## Main results

* `Published2.Links.FatGraph.isSubgraph_iff`: the subgraphs agree.
* `Published2.Links.FatGraph.isInvariant_iff`: the invariant subgraphs agree.
* `Published2.Links.FatGraph.isContractible_iff`: the subgraphs that can be contracted agree.
-/

open Equiv.Perm

namespace Published2.Links.FatGraph

open FatGraphMap (graph graphMap isEdgePath_iff)
open Surface.FatGraph (SameVertex IsWalk)

variable {G : Surface.FatGraph} {A : Set G.Dart} {u v x : G.Dart} {l : List G.Dart}

/-- The marked vertices of a fat graph of the proofs. -/
def markedVertices (G : Surface.FatGraph) : Set (Quotient (SameCycle.setoid G.σ)) :=
  Quotient.mk _ '' G.marked

/-- A vertex is marked when one of its darts is. -/
theorem mk_mem_markedVertices : Quotient.mk _ u ∈ markedVertices G ↔ u ∈ G.marked := by
  refine ⟨?_, fun h => ⟨u, h, rfl⟩⟩
  rintro ⟨d, hd, h⟩
  exact (SameVertex.mem_marked (Quotient.exact h)).1 hd

/-- **The subgraphs agree.** -/
theorem isSubgraph_iff : FatGraphMoves.IsSubgraph (graph G) A ↔ G.IsSubgraph A := Iff.rfl

/-- **The invariant subgraphs agree.** -/
theorem isInvariant_iff (g : G.FatMap G) :
    FatGraphMoves.IsInvariant (graphMap g.toWalkMap) A ↔ g.IsInvariant A := Iff.rfl

/-- The component of a vertex in a subgraph: the vertices to which paths in it lead. -/
theorem mk_mem_component : Quotient.mk _ v ∈ FatGraphMoves.component (graph G) A (Quotient.mk _ u) ↔
    ∃ l, G.IsWalk u l v ∧ ∀ e ∈ l, e ∈ A :=
  exists_congr fun _ => and_congr_left' isEdgePath_iff

/-- Two vertices of one component are equal or joined by a reduced path in the subgraph. -/
theorem exists_isReduced {l' : List G.Dart} (hA : G.IsSubgraph A) (h : G.IsWalk x l u)
    (hl : ∀ e ∈ l, e ∈ A) (h' : G.IsWalk x l' v) (hl' : ∀ e ∈ l', e ∈ A) :
    ∃ m, G.IsWalk u m v ∧ G.IsReduced m ∧ ∀ e ∈ m, e ∈ A := by
  refine ⟨_, (h.revWalk.append h').reduce, Surface.FatGraph.isReduced_reduce _, fun e he => ?_⟩
  rcases List.mem_append.1 (Surface.FatGraph.mem_of_mem_reduce he) with he | he
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    exact hA _ (hl y (List.mem_reverse.1 hy))
  · exact hl' e he

/-- **The subgraphs that can be contracted agree**, for every set of darts of every fat graph. -/
theorem isContractible_iff :
    FatGraphMoves.IsContractible (graph G) (markedVertices G) A ↔ G.IsContractible A := by
  constructor
  · refine fun h => ⟨h.isSubgraph, fun u v l hl hlA hw hr => ?_⟩
    have key : ¬ G.SameVertex u v := fun huv => hl (h.eq_nil (Quotient.mk _ u) l
      (isEdgePath_iff.2 (hw.congr_end huv.symm)) hr hlA)
    refine ⟨key, fun hm => key (Quotient.exact (h.subsingleton (Quotient.mk _ u)
      ⟨mk_mem_component.2 ⟨[], SameVertex.refl G u, by simp⟩, mk_mem_markedVertices.2 hm.1⟩
      ⟨mk_mem_component.2 ⟨l, hw, hlA⟩, mk_mem_markedVertices.2 hm.2⟩))⟩
  · refine fun h => ⟨h.1, fun x p hp hr hpA => ?_, fun x => ?_⟩
    · obtain ⟨u, rfl⟩ := Quotient.mk_surjective x
      by_contra hne
      exact (h.2 u u p hne hpA (isEdgePath_iff.1 hp) hr).1 (SameVertex.refl G u)
    · obtain ⟨u, rfl⟩ := Quotient.mk_surjective x
      rintro y ⟨hy, hym⟩ z ⟨hz, hzm⟩
      obtain ⟨a, rfl⟩ := Quotient.mk_surjective y
      obtain ⟨b, rfl⟩ := Quotient.mk_surjective z
      obtain ⟨l, hl, hlA⟩ := mk_mem_component.1 hy
      obtain ⟨l', hl', hlA'⟩ := mk_mem_component.1 hz
      obtain ⟨m, hm, hmr, hmA⟩ := exists_isReduced h.1 hl hlA hl' hlA'
      rcases eq_or_ne m [] with rfl | hne
      · exact Quotient.sound hm
      · exact absurd ⟨mk_mem_markedVertices.1 hym, mk_mem_markedVertices.1 hzm⟩
          (h.2 a b m hne hmA hm hmr).2

end Published2.Links.FatGraph
