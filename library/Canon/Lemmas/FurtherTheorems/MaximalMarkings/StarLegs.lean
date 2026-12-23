/-
The legs of the star of a piece, and which of them is distinguished.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.CutPiece
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Row
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Turn

/-!
# The distinguished leg of a star

A chart of a piece carries different legs of a star to different edges.  Any of the three edges of
the star of a pair of pants may be the distinguished one.

## Main results

* `FurtherTheorems.MaximalMarkings.injOn_image_leg`: different legs are different edges.
* `FurtherTheorems.MaximalMarkings.isStar_of_leg`: any leg may be distinguished.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings FurtherNotions.LegoGraph
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {C : Set (Set S)} {P V : Set S} {R : ℝ} {a : Finset ℂ} {v p : ℂ} {φ : ℂ → S}

/-- Different legs of a star are different edges. -/
theorem injOn_image_leg (ha : ∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R) (hv : ‖v‖ < R)
    (hv' : v.im < -1 / 2) (hφ : IsPieceChart X C V R a φ) :
    InjOn (fun p => φ '' segment ℝ v p) (vertices R a) := by
  intro p hp q hq h
  by_contra hne
  have hvp : v ≠ p := fun e =>
    (vertex_bounds ha (half_lt_of_vertex hv hv') hp).2.2 (e ▸ vertex_mem ha hv hv')
  obtain ⟨z, hz⟩ : (openSegment ℝ v p).Nonempty := ⟨_, midpoint_mem_openSegment v p⟩
  have hzp : z ≠ p := fun e => hvp (right_mem_openSegment_iff.1 (e ▸ hz))
  have hzv : z ≠ v := fun e => hvp (left_mem_openSegment_iff.1 (e ▸ hz))
  have hzo := segment_sdiff_subset ha hv hv' hp ⟨openSegment_subset_segment ℝ v p hz, hzp⟩
  obtain ⟨w, hw, hwz⟩ : φ z ∈ φ '' segment ℝ v q :=
    Eq.subset h (mem_image_of_mem φ (openSegment_subset_segment ℝ v p hz))
  by_cases hwq : w = q
  · refine notMem_region_of_mem_vertices hφ
      (by linarith [half_lt_of_vertex hv hv']) hq ?_
    rw [← hwq, hwz]
    exact subset_region hφ.2.2.1 (mem_image_of_mem φ hzo)
  · have hwo := segment_sdiff_subset ha hv hv' hq ⟨hw, hwq⟩
    obtain rfl := hφ.2.1 hwo hzo hwz
    exact hzv ((segment_inter_segment ha hv hv' hp hq hne).subset
      ⟨openSegment_subset_segment ℝ v p hz, hw⟩)

/-- **Any leg of the star of a pair of pants may be the distinguished one.** -/
theorem isStar_of_leg (ha : ∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R)
    (hd : (a : Set ℂ).Pairwise fun z w => 1 < dist z w) (h2 : a.card = 2) (hv : ‖v‖ < R)
    (hv' : v.im < -1 / 2) (hφ : IsPieceChart X C (P ∪ X.markedPoints) R a φ)
    (hp : p ∈ vertices R a) :
    IsStar X C P (φ '' openHoledDisc R a)
      ((fun s => φ '' s) '' (segment ℝ v '' vertices R a)) {φ '' segment ℝ v p} := by
  obtain ⟨σ, hσ, hσs⟩ := exists_isModelMap_star ha hd h2 hv hv'
  obtain ⟨_, ⟨q, hq, rfl⟩, hqp⟩ : segment ℝ v p ∈ (fun s => σ '' s) ''
      (segment ℝ (-Complex.I) '' vertices 2 pantsHoles) := hσs ▸ mem_image_of_mem _ hp
  obtain ⟨τ, hτ, hτs, hτq⟩ := exists_tripodTurn hq
  obtain ⟨hφ', hφU⟩ := (hσ.comp hτ).isPieceChart hφ
  have hG : IsStandardGraph 2 pantsHoles (segment ℝ (-Complex.I) '' vertices 2 pantsHoles)
      {segment ℝ (-Complex.I) outerPoint} := by
    refine ⟨pantsHoles_spec, ?_, -Complex.I, by simp, by norm_num, rfl, by simp [outerPoint]⟩
    simp [pantsHoles, Set.pairwise_insert, dist_eq_norm]
    norm_num
  refine Or.inl ⟨2, pantsHoles, _, _, _, ?_, hG, hφ', hφU, ?_, ?_⟩
  · rw [pantsHoles, Finset.card_pair (by norm_num)]
  · rw [← hσs]
    conv_lhs => rw [← hτs]
    simp only [image_image, image_comp]
  · rw [image_singleton, image_comp, image_comp, hτq]
    exact congrArg _ (congrArg _ hqp.symm)

end FurtherTheorems.MaximalMarkings
