/-
Integrals under isometries of Riemannian manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Isometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RegaugeDivergence

/-!
# Integrals under isometries

The Riemannian volume does not depend on the chosen frames.  So an isometry of open sets of two
Riemannian manifolds carries integrals over a subset to those over its image.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.volume_regauge`: the volume for other frames.
* `FurtherProofs.InstantonKnot.MetricFrame.IsIsometry.setIntegral_image`: integrals.
-/

open scoped Manifold ContDiff MeasureTheory
open Set Manifold MeasureTheory

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ}

/-- **The volume** does not depend on the frames. -/
theorem volume_regauge (T : MetricFrame I M n) {S : M → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm : ∀ i j, Measurable[borel M] fun x => S x i j) :
    (T.regauge S hS hm).volume = T.volume := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · exact (Measure.eq_zero_of_isEmpty _).trans (Measure.eq_zero_of_isEmpty _).symm
  · have h := (T.regauge S hS hm).frameVolume_gauge (T.index x)
    rwa [T.gauge_regauge hS hm, T.frameVolume_gauge, eq_comm] at h

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The integral over the image of a set** under an isometry. -/
theorem IsIsometry.setIntegral_image (h : T'.IsIsometry T j) {s : Set N} (hs : s ⊆ j.source)
    (f : M → W) : ∫ y in j '' s, f y ∂T.volume = ∫ x in s, f (j x) ∂T'.volume := by
  obtain ⟨S, hS, hm, h1, -⟩ := h.exists_regauge
  rw [← T.volume_regauge hS hm]
  exact h1.setIntegral_image hs f

end FurtherProofs.InstantonKnot.MetricFrame
