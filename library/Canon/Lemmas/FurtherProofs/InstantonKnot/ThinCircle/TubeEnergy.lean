/-
The energy in flat tubes whose curvature is bounded by functions of the position along the axis.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Rigid

/-!
# The energy in a flat tube

If the curvature of a connection in a part of a flat tube is bounded by a function of the position
along the axis, the energy there is bounded by the integral of the square of this function.

## Main results

* `FurtherProofs.InstantonKnot.FlatTube.IsShellBound.energyDensity_le`: the density on a shell.
* `FurtherProofs.InstantonKnot.FlatTube.setIntegral_energyDensity_le`: the energy.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory Metric
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.FlatTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {ℓ c σ ρ r K : ℝ}
  {F : QuaternionBundle T} {A : M → FormSpace} {φ : ℝ → ℝ}

/-- A bound for the curvature on a shell is not negative. -/
theorem IsShellBound.nonneg {U : FlatTube T ℓ c σ ρ} (h : U.IsShellBound F A r φ) (hr : 0 < r)
    (s : ℝ) : 0 ≤ φ s :=
  le_trans (by positivity) (h.norm_curvature_le (v := (s, EuclideanSpace.single 0 (2 * r)))
    (by simp [abs_of_pos hr]; linarith) (by simp [abs_of_pos hr]; linarith) 0 0)

/-- The density of the energy on a shell. -/
theorem IsShellBound.energyDensity_le {U : FlatTube T ℓ c σ ρ} (h : U.IsShellBound F A r φ)
    {p : ℝ × EuclideanSpace ℝ (Fin 3)} (hp : p ∈ tubeDomain r (16 * r)) :
    (c * r) ^ 4 * F.energyDensity A (U.map p) ≤ 8 * φ p.1 ^ 2 := by
  have h1 := F.two_mul_energyDensity A (U.map p)
  have h2 : ∑ i, ∑ j, (c * r) ^ 4 * ‖F.curvature A i j (U.map p)‖ ^ 2 ≤
      ∑ _i : Fin 4, ∑ _j : Fin 4, φ p.1 ^ 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      have h3 := pow_le_pow_left₀ (by positivity) (h.norm_curvature_le hp.1 hp.2 i j) 2
      exact le_of_eq_of_le (by ring) h3
  simp only [← Finset.mul_sum, ← h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h2
  push_cast at h2
  linarith

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- The energy in a part of the tube. -/
theorem setIntegral_energyDensity_le (U : FlatTube T ℓ c σ ρ) (hℓ : 0 < ℓ) (hc : 0 < c) (hr : 0 < r)
    (hA : F.IsConnection A) {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : MeasurableSet S)
    (hSσ : ∀ y ∈ S, σ < ‖y‖ ∧ ‖y‖ < ρ) (hSr : S ⊆ closedBall 0 (8 * r)) (hφ : Continuous φ)
    (hK : 0 ≤ K) (h : ∀ v, v.2 ∈ S → (c * r) ^ 4 * F.energyDensity A (U.map v) ≤ K * φ v.1 ^ 2) :
    ∫ x in U.map '' {v | v.2 ∈ S}, F.energyDensity A x ∂T.volume ≤
      K * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 8) *
        (r⁻¹ * ∫ s in (0 : ℝ)..ℓ, φ s ^ 2) := by
  set V := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 8) with hV
  have hi : 0 ≤ ∫ s in (0 : ℝ)..ℓ, φ s ^ 2 :=
    intervalIntegral.integral_nonneg hℓ.le fun s _ => sq_nonneg _
  have hφ2 : Continuous fun s => K / (c * r) ^ 4 * φ s ^ 2 := by fun_prop
  have h1 : ∫⁻ s in Ico 0 ℓ, ENNReal.ofReal (K / (c * r) ^ 4 * φ s ^ 2) =
      ENNReal.ofReal (K / (c * r) ^ 4 * ∫ s in (0 : ℝ)..ℓ, φ s ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((hφ2.integrableOn_Icc (a := 0) (b := ℓ)).mono_set Ico_subset_Icc_self)
      (ae_of_all _ fun s => by positivity), integral_const_mul, integral_Ico_eq_integral_Ioc,
      intervalIntegral.integral_of_le hℓ.le]
  have h2 : volume (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (8 * r)) =
      ENNReal.ofReal (r ^ 3 * V) := by
    rw [mul_comm 8 r, Measure.addHaar_closedBall_mul_of_pos volume _ hr, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (by positivity), hV, ofReal_measureReal measure_closedBall_lt_top.ne]
  have h3 : ∫⁻ x in U.map '' {v | v.2 ∈ S}, ENNReal.ofReal (F.energyDensity A x) ∂T.volume ≤
      ENNReal.ofReal (K * V * (r⁻¹ * ∫ s in (0 : ℝ)..ℓ, φ s ^ 2)) := by
    rw [U.setLIntegral_slices hℓ hc hS hSσ]
    calc _ ≤ ENNReal.ofReal (c ^ 4) *
        ∫⁻ v in Ico 0 ℓ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (8 * r),
          ENNReal.ofReal (K / (c * r) ^ 4 * φ v.1 ^ 2) := by
          refine mul_le_mul_right ((setLIntegral_mono' (measurableSet_Ico.prod hS)
            fun v hv => ENNReal.ofReal_le_ofReal ?_).trans
              (lintegral_mono_set (prod_mono_right hSr))) _
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
          exact h v hv.2
      _ = _ := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
          simp only [lintegral_const, Measure.restrict_apply_univ]
          rw [lintegral_mul_const _ (by fun_prop), h1, h2, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => F.energyDensity_nonneg A x)
    (QuaternionBundle.continuous_energyDensity hA).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3

end FurtherProofs.InstantonKnot.FlatTube
