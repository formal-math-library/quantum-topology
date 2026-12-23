/-
The link of a grid diagram as a subcomplex of the join of two circles.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Join
import Canon.Lemmas.Links3.SimplicialComplex.Join
import Canon.Published2.ArcPresentation

/-!
# Arc presentations in the join of two circles

The proof that bounds the number of moves lists the simplices of the join of two circles and, for a
grid diagram, those of the arcs of its link.  They are the simplices of Dynnikov's triangulation of
the three-sphere and of the link in it.

## Main results

* `Published2.Links.ArcPresentation.mem_joinFaces_iff`: the triangulation.
* `Published2.Links.ArcPresentation.mem_arcFaces_iff`: the link.
-/

open LowDimensionalTopology.GridJoin

namespace Published2.Links.ArcPresentation

variable {n : ℕ}

/-- **The triangulations agree**, for every number of arcs. -/
theorem mem_joinFaces_iff [NeZero n] {σ : Finset (Fin n ⊕ Fin n)} :
    σ ∈ joinFaces n ↔ σ ∈ Published2.ArcPresentation.triangulation n := by
  have h₁ : ∀ i : Fin n, gapFace i = {Sum.inl i, Sum.inl (finRotate n i)} := fun i => by
    simp [gapFace, finRotate_apply]
  have h₂ : ∀ i : Fin n, slabFace i = {Sum.inr i, Sum.inr (finRotate n i)} := fun i => by
    simp [slabFace, finRotate_apply]
  refine mem_joinFaces.trans (Iff.trans (and_congr_right fun hσ => ⟨?_, ?_⟩)
    Published3.mem_join_iff.symm)
  · rintro ⟨i, j, h⟩
    refine ⟨σ ∩ gapFace i, σ ∩ slabFace j, ?_, ?_, ?_⟩
    · exact (σ ∩ gapFace i).eq_empty_or_nonempty.imp id fun h =>
        ⟨h, _, ⟨i, rfl⟩, h₁ i ▸ Finset.inter_subset_right⟩
    · exact (σ ∩ slabFace j).eq_empty_or_nonempty.imp id fun h =>
        ⟨h, _, ⟨j, rfl⟩, h₂ j ▸ Finset.inter_subset_right⟩
    · rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 h]
  · rintro ⟨s, t, hs, ht, rfl⟩
    have hs : ∃ i, s ⊆ gapFace i := by
      rcases hs with rfl | ⟨-, _, ⟨i, rfl⟩, h⟩
      exacts [⟨0, Finset.empty_subset _⟩, ⟨i, h₁ i ▸ h⟩]
    have ht : ∃ j, t ⊆ slabFace j := by
      rcases ht with rfl | ⟨-, _, ⟨j, rfl⟩, h⟩
      exacts [⟨0, Finset.empty_subset _⟩, ⟨j, h₂ j ▸ h⟩]
    exact hs.imp fun i hi => ht.imp fun j hj => Finset.union_subset_union hi hj

/-- **The links agree**, for every grid diagram. -/
theorem mem_arcFaces_iff {G : _root_.Grid.Diagram n} {σ : Finset (Fin n ⊕ Fin n)} :
    σ ∈ arcFaces G ↔ σ ∈ Published2.ArcPresentation.link G := by
  rw [mem_arcFaces]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨i, r, rfl | rfl, h⟩
    exacts [⟨_, ⟨i, .inl rfl⟩, h⟩, ⟨_, ⟨i, .inr rfl⟩, h⟩]
  · rintro ⟨_, ⟨i, rfl | rfl⟩, h⟩
    exacts [⟨i, _, .inl rfl, h⟩, ⟨i, _, .inr rfl, h⟩]

end Published2.Links.ArcPresentation
