/-
The volume of a manifold with a neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Surface
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.StretchedNeck

/-!
# The volume of a manifold with a neck

A manifold with a long neck has a large volume.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.HasNeck.mul_volume_le`: it is at least that of the
  neck.
* `FurtherProofs.InstantonKnot.MetricFrame.HasNeck.le_volume`: necks along a torus of volume one.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame.HasNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {n : ℕ} {T : MetricFrame I M (n + 1)}
  {ℓ : ℝ}

/-- **The volume** of a manifold with a neck is at least that of the neck. -/
theorem mul_volume_le {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]
    [IsManifold J ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [BoundarylessManifold J Y]
    [SecondCountableTopology Y] [SigmaCompactSpace Y] {N : MetricFrame J Y n} {c : ℝ × Y → M}
    (h : T.HasNeck N c ℓ) : ENNReal.ofReal ℓ * N.volume univ ≤ T.volume univ := by
  obtain ⟨b, e, -, -, -, he, hs, -⟩ := h
  have h1 := he.lintegral_comp (f := fun _ => 1) aemeasurable_const
  rw [hs, N.volume_cylinder, setLIntegral_one, setLIntegral_one, Measure.prod_prod,
    Real.volume_Ioo, sub_zero] at h1
  exact h1.trans_le (measure_mono (subset_univ _))

/-- The volume is at least the length of a neck along a torus of volume one. -/
theorem le_volume [BoundarylessManifold I M] [CompactSpace M] {c : ℝ × FlatTorus n → M}
    (h : T.HasNeck (unitTorus n) c ℓ) : ℓ ≤ T.volume.real univ := by
  have h1 := h.mul_volume_le
  have h2 : (unitTorus n).volume = FlatTorus.haar n := FlatTorus.frameVolume_torusFrame_eq_haar
  rw [h2, measure_univ, mul_one] at h1
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h1

end FurtherProofs.InstantonKnot.MetricFrame.HasNeck
