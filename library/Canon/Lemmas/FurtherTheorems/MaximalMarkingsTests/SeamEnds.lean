/-
The ends of the seam between the holes, if it closes up.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ImageMarking
import Canon.Lemmas.BordismPresentation.Markings.Lego.SeamLoop
import Canon.Lemmas.Surface.Curve

/-!
# The ends of a closed seam

A chart of a pair of pants maps the segment between the lowest points of the holes to a simple
closed curve only if it maps these two points to one.

## Main results

* `FurtherTheorems.MaximalMarkings.OneHoledTorus.map_leftPoint_eq_of_isSimpleClosedCurve`
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar

namespace FurtherTheorems.MaximalMarkings.OneHoledTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {D : Set (Set S)} {V : Set S} {φ : ℂ → S}

/-- Between its ends the segment runs inside the pair of pants. -/
theorem openSegment_subset : openSegment ℝ leftPoint rightPoint ⊆ openHoledDisc 2 pantsHoles := by
  intro z hz
  refine BordismPresentation.Markings.longitude_mem_open
    (openSegment_subset_segment ℝ _ _ hz) ?_ ?_ <;>
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    simp [leftPoint, rightPoint]
    linarith

/-- A chart maps no point of the circles into the piece. -/
theorem map_notMem_of_mem_circle (hφ : IsPieceChart X D V 2 pantsHoles φ) {C : Set ℂ}
    (hC : C ∈ circles 2 pantsHoles) {z : ℂ} (hz : z ∈ C) :
    φ z ∉ φ '' openHoledDisc 2 pantsHoles := by
  intro h
  obtain ⟨x, -, hU⟩ := hφ.2.2.1
  have h := connectedComponentIn_subset _ _ (hU.subset h)
  rcases (hφ.2.2.2.2.1 C hC).2 with h' | ⟨y, -, h'⟩
  · exact h (.inr ⟨_, h', mem_image_of_mem φ hz⟩)
  · exact h (.inl (connectedComponentIn_subset _ _ (h'.subset (mem_image_of_mem φ hz))))

/-- **A seam closes up only at one point.** -/
theorem map_leftPoint_eq_of_isSimpleClosedCurve (hφ : IsPieceChart X D V 2 pantsHoles φ)
    (h : IsSimpleClosedCurve (φ '' segment ℝ leftPoint rightPoint)) :
    φ leftPoint = φ rightPoint := by
  by_contra hne
  have hl := map_notMem_of_mem_circle hφ (.inr ⟨-1, by simp [pantsHoles], rfl⟩)
    (z := leftPoint) (by simp [leftPoint, sub_eq_add_neg, add_comm (-1 : ℂ)])
  have hr := map_notMem_of_mem_circle hφ (.inr ⟨1, by simp [pantsHoles], rfl⟩)
    (z := rightPoint) (by simp [rightPoint])
  refine h.not_isPreconnected_diff_pair (mem_image_of_mem φ (left_mem_segment ℝ _ _))
    (mem_image_of_mem φ (right_mem_segment ℝ _ _)) hne ?_
  convert (convex_openSegment leftPoint rightPoint).isPreconnected.image φ
    (hφ.1.mono (openSegment_subset.trans (BordismPresentation.openHoledDisc_subset _ _))) using 1
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    exact mem_image_of_mem φ (mem_openSegment_of_ne_left_right (fun e => h (.inl (e ▸ rfl)))
      (fun e => h (.inr (e ▸ rfl))) hz)
  · rintro ⟨z, hz, rfl⟩
    refine ⟨mem_image_of_mem φ (openSegment_subset_segment ℝ _ _ hz), ?_⟩
    rintro (e | e)
    · exact hl (e ▸ mem_image_of_mem φ (openSegment_subset hz))
    · exact hr ((mem_singleton_iff.1 e) ▸ mem_image_of_mem φ (openSegment_subset hz))

end FurtherTheorems.MaximalMarkings.OneHoledTorus
