/-
Vertices of fat graphs split along an interval, in the proofs and in the official sense.
-/
import Canon.Lemmas.Links2.Proofs.FatGraph.Slide
import Canon.Lemmas.Surface.FatGraph.Splitting.VertexSplit

/-!
# Vertices split along an interval

The proofs on mapping classes split a vertex of a fat graph so that an interval of its darts gets a
vertex of its own, joined by a new edge to the vertex of the other darts.  This is an official
expansion of the vertex.

## Main result

* `Published2.Links.FatGraph.exists_intervalSplit_equiv`: the split graph is the expanded graph.
-/

open Equiv.Perm Function

namespace Published2.Links.FatGraph

open SurfaceFatGraph (toFatGraph)
open Surface.FatGraph (IntervalSplit)

variable {G : Surface.FatGraph} (P : G.IntervalSplit)

/-- The darts before and at the end of the interval start at one vertex. -/
private theorem sameVertex_before_last : G.SameVertex P.before P.last :=
  (sameCycle_symm_apply_left.2 (SameCycle.refl _ _)).trans (Surface.FatGraph.sameVertex_σ_pow _ _)

/-- The official fat graph in which the vertex of the interval is expanded, so that the darts of the
interval belong to the new vertex. -/
noncomputable abbrev expandedInterval :
    FatGraph (Option (Quotient (SameCycle.setoid G.σ))) (G.Dart ⊕ Bool) :=
  FatGraphMove.expand (toFatGraph G) P.before P.last
    (target_toFatGraph (sameVertex_before_last P))

open Classical in
private theorem surjective_target_expandedInterval :
    Surjective (expandedInterval P).target := by
  have h := sameVertex_before_last P
  rintro (_ | v)
  · exact ⟨.inr true, rfl⟩
  obtain ⟨d, rfl⟩ := Quotient.mk_surjective v
  by_cases hd : d ∈ G.σ.arc P.before P.last
  · exact ⟨.inr false, congrArg some (target_toFatGraph (h.trans (sameCycle_of_mem_arc G.σ h hd)))⟩
  · exact ⟨.inl d, if_neg hd⟩

/-- The cyclic orders after the expansion are those of the split graph. -/
private theorem next_expandedInterval : (expandedInterval P).next = P.splitσ := by
  have h := P.last_ne_before
  have e : (expandedInterval P).next = (toFatGraph G).expandNext P.before P.last := rfl
  refine Equiv.ext fun i => ?_
  rw [e]
  rcases i with i | _ | _
  · by_cases h1 : i = P.last
    · rw [h1, FatGraph.expandNext_inl_right]
      exact P.σ_last.symm
    by_cases h2 : i = P.before
    · rw [h2, FatGraph.expandNext_inl_left _ h.symm]
      exact P.σ_before.symm
    · rw [FatGraph.expandNext_inl_of_ne _ h2 h1]
      exact (P.σ_inl h1 h2).symm
  · exact FatGraph.expandNext_inr_false _ h.symm
  · rw [FatGraph.expandNext_inr_true]
    exact congrArg _ (G.σ.apply_symm_apply _)

/-- **Vertices split along an interval**: the graph of the proofs in which an interval gets a vertex
of its own is the official one in which the vertex is expanded there.  There are no marks. -/
theorem exists_intervalSplit_equiv :
    (expandedInterval P).marked = ∅ ∧ (expandedInterval P).markedVertices = ∅ ∧
    (expandedInterval P).reverse = (toFatGraph P.graph).reverse ∧
    (expandedInterval P).next = (toFatGraph P.graph).next ∧
    ∃ ν : Quotient (SameCycle.setoid P.graph.σ) ≃ Option (Quotient (SameCycle.setoid G.σ)),
      ∀ i, (expandedInterval P).target i = ν ((toFatGraph P.graph).target i) :=
  ⟨rfl, Set.image_empty _, rfl, next_expandedInterval P, exists_vertex_equiv
    (Γ := toFatGraph P.graph) Quotient.mk_surjective (surjective_target_expandedInterval P)
    (.refl _) (DFunLike.congr_fun (next_expandedInterval P))⟩

end Published2.Links.FatGraph
