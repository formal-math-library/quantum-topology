/-
Two markings of a sphere with holes, drawn below in the same chart.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.LowerStar

/-!
# Markings drawn in the same chart

Two markings without cuts whose edges are drawn in the lower half of one chart have the same edges,
up to a homeomorphism of the surface.

## Main result

* `FurtherTheorems.MaximalMarkings.exists_image_edges_eq`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {M N : Marking X} {R : ℝ} {a : Finset ℂ} {φ : ℂ → S}

omit [FiniteDimensional ℝ E] in
/-- All edges of a marking without cuts lie in the piece which a chart covers. -/
theorem exists_isLowerStar_edges (h : IsRowDisc R a) (hM : M.curves = ∅)
    (hφ : IsPieceChart X ∅ X.markedPoints R a φ) (hint : φ '' openHoledDisc R a = I.interior S)
    (hs : ∀ A ∈ M.edges, A ⊆ φ '' lowerHalf R a) :
    ∃ L p, IsLowerStar R a L p ∧ M.edges = (fun v => φ '' L v) '' vertices R a := by
  have hp : M.points = ∅ := subset_empty_iff.1 (M.points_subset.trans (by simp [hM]))
  have hall : seamsIn M.edges (φ '' openHoledDisc R a) = M.edges := by
    refine subset_antisymm (fun _ h => h.1) fun A hA => ⟨hA, (M.edge_meets A hA).mono
      (inter_subset_inter_right _ ?_)⟩
    rw [hint, ← ModelWithCorners.compl_boundary]
    exact compl_subset_compl.2 subset_union_left
  have := (isPieceStar M (hM ▸ hφ.2.2.1)).exists_isLowerStar (isCutSystem M) h
    (by rwa [hM, hp, empty_union]) fun A hA => hs A hA.1
  rwa [hall] at this

/-- **Markings drawn in the same chart** have the same edges up to a homeomorphism. -/
theorem exists_image_edges_eq (h : IsRowDisc R a) (hM : M.curves = ∅) (hN : N.curves = ∅)
    (hφ : IsPieceChart X ∅ X.markedPoints R a φ) (hint : φ '' openHoledDisc R a = I.interior S)
    (hs : ∀ A ∈ M.edges, A ⊆ φ '' lowerHalf R a) (ht : ∀ A ∈ N.edges, A ⊆ φ '' lowerHalf R a) :
    ∃ k : homeoGroup X.orientation (∅ : Set S),
      (fun A => (k : S ≃ₜ S) '' A) '' M.edges = N.edges := by
  have := X.t2Space
  obtain ⟨L, p, hL, hLM⟩ := exists_isLowerStar_edges h hM hφ hint hs
  obtain ⟨L', p', hL', hLN⟩ := exists_isLowerStar_edges h hN hφ hint ht
  obtain ⟨u, hu, hus⟩ := hL.exists_isotopicThrough h hL'
  obtain ⟨k, -, -, hk⟩ := exists_pushHomeo_of_isOpen (hint ▸ I.isOpen_interior (n := ∞) (by simp))
    hφ hu
  refine ⟨k, ?_⟩
  rw [hLM, hLN, image_image]
  refine image_congr fun v hv => ?_
  rw [← hus v hv, ← image_comp, ← image_comp]
  exact image_congr fun z hz => hk z (hL.subset_lowerHalf h hv hz).1

end FurtherTheorems.MaximalMarkings
