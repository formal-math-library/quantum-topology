/-
The marked points on the circles of a chart.
-/
import Canon.Lemmas.BordismPresentation.Markings.PiecePush
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Basic

/-!
# Marked points on the circles of a chart

A chart of a piece maps only the lowest points of the circles to marked points.

## Main results

* `FurtherTheorems.MaximalMarkings.IsCutSystem.mem_vertices`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {C : Set (Set S)} {P : Set S} {R : ℝ} {a : Finset ℂ} {φ : ℂ → S}

/-- Every circle of a disc with holes contains its lowest point. -/
theorem exists_vertex_mem (hR : 0 ≤ R) {K : Set ℂ} (hK : K ∈ circles R a) :
    ∃ v ∈ vertices R a, v ∈ K := by
  rcases hK with rfl | ⟨z, hz, rfl⟩
  · exact ⟨_, .inl rfl, by simp [abs_of_nonneg hR]⟩
  · exact ⟨_, .inr ⟨z, hz, rfl⟩, by simp⟩

/-- Only one point of a circle lies over a marked point. -/
theorem IsCutSystem.eq_of_mem_circle (hC : IsCutSystem I C P)
    (hφ : IsPieceChart X C (P ∪ X.markedPoints) R a φ) {K : Set ℂ} (hK : K ∈ circles R a) {v w : ℂ}
    (hv : v ∈ K) (hw : w ∈ K) (hv' : φ v ∈ P ∪ X.markedPoints) (hw' : φ w ∈ P ∪ X.markedPoints) :
    v = w := by
  obtain ⟨hi, hc⟩ := hφ.2.2.2.2.1 K hK
  refine hi hv hw ?_
  have hv := mem_image_of_mem φ hv
  have hw := mem_image_of_mem φ hw
  rcases hc with hc | ⟨y, hy, he⟩
  · have key : ∀ q ∈ P ∪ X.markedPoints, q ∈ φ '' K → q ∈ P := fun q hq hqK =>
      hq.resolve_right fun h => disjoint_left.1 (hC.disjoint_boundary _ hc) hqK
        (X.markedPoints_subset h)
    exact (hC.existsUnique_point _ hc).unique ⟨key _ hv' hv, hv⟩ ⟨key _ hw' hw, hw⟩
  · have key : ∀ q ∈ P ∪ X.markedPoints, q ∈ φ '' K →
        q ∈ X.markedPoints ∧ q ∈ connectedComponentIn (I.boundary S) y := fun q hq hqK =>
      ⟨hq.resolve_left fun h => by
        obtain ⟨c, hc, hqc⟩ := mem_sUnion.1 (hC.points_subset h)
        exact disjoint_left.1 (hC.disjoint_boundary c hc) hqc
          (connectedComponentIn_subset _ _ (he ▸ hqK)), he ▸ hqK⟩
    exact (X.existsUnique_markedPoint y hy).unique (key _ hv' hv) (key _ hw' hw)

/-- Only the lowest points of the circles lie over marked points. -/
theorem IsCutSystem.mem_vertices (hC : IsCutSystem I C P) (hR : 0 ≤ R)
    (hφ : IsPieceChart X C (P ∪ X.markedPoints) R a φ) {z : ℂ} (hz : z ∈ holedDisc R a)
    (hzo : z ∉ openHoledDisc R a) (hp : φ z ∈ P ∪ X.markedPoints) : z ∈ vertices R a := by
  obtain ⟨K, hK, hzK⟩ := (mem_openHoledDisc_or_mem_circle hz).resolve_left hzo
  obtain ⟨v, hv, hvK⟩ := exists_vertex_mem hR hK
  exact hC.eq_of_mem_circle hφ hK hzK hvK hp (hφ.2.2.2.2.2 hv) ▸ hv

end FurtherTheorems.MaximalMarkings
