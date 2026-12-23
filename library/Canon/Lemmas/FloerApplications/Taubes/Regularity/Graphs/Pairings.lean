/-
Families of functions on a holomorphic curve and their integrals in a chart.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Functions

/-!
# Integrals of families of functions

The integral of a function against a density is continuous in the function.  If a family of
functions is nearly linear in the parameter, the integral is zero for one of them.

## Main results

* `FarFloer.Taubes.exists_chartPairing_eq_zero`: a parameter with integral zero.
-/

universe u

open Complex EmbeddedContact MeasureTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {z₀ : v.Domain} {θ : ℂ → ℂ} {g q : v.Domain → ℂ}
  {f : ℝ → v.Domain → ℂ} {U : Set v.Domain} {b L r : ℝ}

/-- Pairings of small functions are small. -/
theorem abs_chartPairing_le (hθ : Continuous θ) (hθc : HasCompactSupport θ)
    (h : ∀ w ∈ tsupport θ, ‖g ((chartAt ℂ z₀).symm w)‖ ≤ b) :
    |chartPairing z₀ θ g| ≤ b * ∫ w, ‖θ w‖ := by
  have h1 : Integrable fun w => ‖θ w‖ := hθ.norm.integrable_of_hasCompactSupport hθc.norm
  rw [← integral_const_mul, chartPairing, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (h1.const_mul b) (.of_forall fun w => ?_)
  by_cases hw : w ∈ tsupport θ
  · refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h w hw) (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hw]

/-- **Intermediate values of the pairings** of a family of functions that is nearly linear in the
parameter. -/
theorem exists_chartPairing_eq_zero (hθ : Continuous θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' U) (hU : IsOpen U)
    (hr : 0 ≤ r) (hq : ContinuousOn q U) (hf : ∀ c ∈ Icc (-r) r, ContinuousOn (f c) U)
    (hL : ∀ c ∈ Icc (-r) r, ∀ c' ∈ Icc (-r) r, ∀ w ∈ tsupport θ,
      ‖f c ((chartAt ℂ z₀).symm w) - f c' ((chartAt ℂ z₀).symm w)‖ ≤ L * |c - c'|)
    (hb : ∀ c ∈ Icc (-r) r, ∀ w ∈ tsupport θ,
      ‖f c ((chartAt ℂ z₀).symm w) - c • q ((chartAt ℂ z₀).symm w)‖ ≤ b)
    (hbr : b * ∫ w, ‖θ w‖ ≤ r * |chartPairing z₀ θ q|) :
    ∃ c ∈ Icc (-r) r, chartPairing z₀ θ (f c) = 0 := by
  have h1 : ContinuousOn (fun c => chartPairing z₀ θ (f c)) (Icc (-r) r) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := (L * ∫ w, ‖θ w‖).toNNReal)
      fun c hc c' hc' => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, ← chartPairing_sub hθ hθc hθs hU (hf c hc) (hf c' hc')]
    refine (abs_chartPairing_le hθ hθc (hL c hc c' hc')).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _)
  have h2 (c : ℝ) (hc : c ∈ Icc (-r) r) :
      |chartPairing z₀ θ (f c) - c * chartPairing z₀ θ q| ≤ r * |chartPairing z₀ θ q| := by
    rw [← chartPairing_smul, ← chartPairing_sub hθ hθc hθs hU (hf c hc) (hq.const_smul c)]
    exact (abs_chartPairing_le hθ hθc (hb c hc)).trans hbr
  have hr1 : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  have hr2 : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have h3 := abs_le.1 (h2 r hr1)
  have h4 := abs_le.1 (h2 (-r) hr2)
  obtain h0 | h0 := abs_cases (chartPairing z₀ θ q)
  · rw [h0.1] at h3 h4
    exact isPreconnected_Icc.intermediate_value hr2 hr1 h1 ⟨by linarith, by linarith⟩
  · rw [h0.1] at h3 h4
    exact isPreconnected_Icc.intermediate_value hr1 hr2 h1 ⟨by linarith, by linarith⟩

end FarFloer.Taubes
