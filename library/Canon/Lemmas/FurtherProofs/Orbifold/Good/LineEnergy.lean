/-
The energy of connections on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.SliceEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderVolume

/-!
# The energy on a cylinder

The energy of a connection on the cylinder over a closed three-orbifold is the integral of the
energies in the slices, whether they are finite or not.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.lintegral_curvature_eq`: the energy as an integral
  over the cylinder.
* `FurtherProofs.Orbifold.QuaternionBundle.integrable_sliceEnergy_of_le`: finite energy.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [I.Boundaryless] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {A : ℝ × N → FormSpace}

/-- The energy over the times in a set. -/
theorem setLIntegral_curvature_eq (hA : F.cylinder.IsConnection A) {s : Set ℝ} :
    ∫⁻ p in s ×ˢ univ, ENNReal.ofReal (∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ p‖ ^ 2)
      ∂T.cylinder.volume = ∫⁻ t in s, ENNReal.ofReal (F.sliceEnergy A t) := by
  have h1 : Continuous fun p : ℝ × N => ∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ p‖ ^ 2 :=
    hA.continuous_sum_sq_curvature_zero
  rw [T.volume_cylinder, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ h1.measurable.ennreal_ofReal.aemeasurable]
  refine lintegral_congr fun t => (ofReal_integral_eq_lintegral_ofReal ?_
    (ae_of_all _ fun y => Finset.sum_nonneg fun i _ => sq_nonneg _)).symm
  exact (h1.comp (Continuous.prodMk_right t)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **The energy** as an integral over the cylinder. -/
theorem lintegral_curvature_eq (hA : F.cylinder.IsConnection A) :
    ∫⁻ p, ENNReal.ofReal (∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ p‖ ^ 2)
      ∂T.cylinder.volume = ∫⁻ t, ENNReal.ofReal (F.sliceEnergy A t) := by
  simpa using setLIntegral_curvature_eq hA (s := univ)

/-- **Connections of finite energy.** -/
theorem integrable_sliceEnergy_of_le (hA : F.cylinder.IsConnection A) {e : ℝ} (he : 0 ≤ e)
    (h : ∫⁻ p, ENNReal.ofReal (∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ p‖ ^ 2)
      ∂T.cylinder.volume ≤ ENNReal.ofReal e) :
    Integrable (F.sliceEnergy A) ∧ ∫ t, F.sliceEnergy A t ≤ e := by
  rw [lintegral_curvature_eq hA] at h
  have h0 : 0 ≤ᵐ[volume] F.sliceEnergy A := ae_of_all _ fun t => sliceEnergy_nonneg A t
  have h1 : Integrable (F.sliceEnergy A) :=
    (lintegral_ofReal_ne_top_iff_integrable hA.continuous_sliceEnergy.aestronglyMeasurable h0).1
      (h.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨h1, (ENNReal.ofReal_le_ofReal_iff he).1 ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal h1 h0]

end FurtherProofs.Orbifold.QuaternionBundle
