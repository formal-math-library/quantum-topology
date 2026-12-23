/-
The equation of a path in a Hilbert space with a symmetric operator which changes its sign.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.FlatFamily
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The energy of a path in a Hilbert space

Let `u` be a path in a Hilbert space with bounded support, let `v` be its image under a symmetric
operator, and let `K` be a bounded symmetric operator and `ρ` a function of the time.  The square
of the norm of `± u' + v + ρ K u` is the sum of those of `u'` and `v + ρ K u`, up to a term with the
derivative of `ρ`.

## Main definitions

* `FurtherProofs.PropertyP.IsSymmetricPath u u' v`: the path, its derivative and its image.

## Main results

* `FurtherProofs.PropertyP.IsSymmetricPath.integral_add`: the identity.
* `FurtherProofs.PropertyP.IsSymmetricPath.integral_norm_sq_le`: the two squares bound that of
  `u`.
* `FurtherProofs.PropertyP.IsSymmetricPath.integral_deriv_mul_inner_le`: the last term, for a
  small negative operator `K`.
-/

open scoped RealInnerProductSpace Topology ContDiff
open MeasureTheory Set Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- The path `u` has the derivative `u'`, and `v` is its image under a symmetric operator.  Both
vanish for large times. -/
structure IsSymmetricPath (u u' v : ℝ → 𝓗) : Prop where
  hasDerivAt (t : ℝ) : HasDerivAt u (u' t) t
  continuous_deriv : Continuous u'
  continuous_image : Continuous v
  symm (s t : ℝ) : ⟪v s, u t⟫ = ⟪u s, v t⟫
  hasCompactSupport : HasCompactSupport u
  hasCompactSupport_image : HasCompactSupport v

namespace IsSymmetricPath

variable {u u' v : ℝ → 𝓗} (h : IsSymmetricPath u u' v) {K : 𝓗 →L[ℝ] 𝓗} {ρ : ℝ → ℝ} {σ : ℝ}
include h

theorem continuous : Continuous u :=
  continuous_iff_continuousAt.2 fun t => (h.hasDerivAt t).continuousAt

theorem hasCompactSupport_deriv : HasCompactSupport u' := by
  have h1 : u' = deriv u := funext fun t => (h.hasDerivAt t).deriv.symm
  rw [h1]
  exact h.hasCompactSupport.deriv

/-- The derivative of the quadratic form of the symmetric operator. -/
theorem hasDerivAt_inner (t : ℝ) : HasDerivAt (fun t => ⟪u t, v t⟫) (2 * ⟪u' t, v t⟫) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : slope (fun t => ⟪u t, v t⟫) t = fun s => ⟪slope u t s, v s + v t⟫ := funext fun s => by
    have h2 : ⟪u s, v s⟫ - ⟪u t, v t⟫ = ⟪u s - u t, v s + v t⟫ := by
      rw [inner_sub_left, inner_add_right, inner_add_right, ← h.symm s t,
        real_inner_comm (v s) (u t)]
      ring
    rw [slope_def_module, slope_def_module, real_inner_smul_left, ← h2, smul_eq_mul]
  rw [h1]
  have h2 : Tendsto (fun s => ⟪slope u t s, v s + v t⟫) (𝓝[≠] t) (𝓝 ⟪u' t, v t + v t⟫) :=
    (hasDerivAt_iff_tendsto_slope.1 (h.hasDerivAt t)).inner
      (((h.continuous_image.tendsto t).mono_left nhdsWithin_le_nhds).add_const (v t))
  rwa [← two_smul ℝ (v t), real_inner_smul_right] at h2

/-- A continuous function which vanishes with the path is integrable. -/
theorem integrable {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ t, u t = 0 → u' t = 0 → v t = 0 → f t = 0) : Integrable f := by
  refine hf.integrable_of_hasCompactSupport (HasCompactSupport.intro
    ((h.hasCompactSupport.isCompact.union h.hasCompactSupport_deriv.isCompact).union
      h.hasCompactSupport_image.isCompact) fun t ht => ?_)
  simp only [mem_union, not_or] at ht
  exact h0 t (image_eq_zero_of_notMem_tsupport ht.1.1) (image_eq_zero_of_notMem_tsupport ht.1.2)
    (image_eq_zero_of_notMem_tsupport ht.2)

/-- **The identity of the energy.** -/
theorem integral_add (hK : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫) (hρ : ContDiff ℝ 1 ρ) (hσ : σ ^ 2 = 1) :
    ∫ t, (‖u' t‖ ^ 2 + ‖v t + ρ t • K (u t)‖ ^ 2) =
      (∫ t, ‖σ • u' t + (v t + ρ t • K (u t))‖ ^ 2) + σ * ∫ t, deriv ρ t * ⟪K (u t), u t⟫ := by
  have hu := h.continuous
  have hu' := h.continuous_deriv
  have hv := h.continuous_image
  have hρ' := hρ.continuous_deriv le_rfl
  have h1 : ∀ t, HasDerivAt (fun t => ⟪u t, v t⟫ + ρ t * ⟪K (u t), u t⟫)
      (2 * ⟪u' t, v t + ρ t • K (u t)⟫ + deriv ρ t * ⟪K (u t), u t⟫) t := fun t => by
    refine ((h.hasDerivAt_inner t).add ((hρ.differentiable one_ne_zero t).hasDerivAt.mul
      ((K.hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt t)).inner ℝ (h.hasDerivAt t)))).congr_deriv ?_
    rw [inner_add_right, real_inner_smul_right, hK (u' t) (u t), real_inner_comm (K (u t)) (u' t)]
    simp only [Function.comp_apply, real_inner_comm]
    ring
  have hi := h.integrable
    (f := fun t => 2 * ⟪u' t, v t + ρ t • K (u t)⟫ + deriv ρ t * ⟪K (u t), u t⟫) (by fun_prop)
      fun t h0 h1 _ => by simp [h0, h1]
  have h2 := integral_eq_zero_of_hasDerivAt_of_integrable h1 hi
    (h.integrable (by fun_prop) fun t h0 _ _ => by simp [h0])
  have h3 : ∫ t, (‖u' t‖ ^ 2 + ‖v t + ρ t • K (u t)‖ ^ 2 + σ * (2 * ⟪u' t, v t + ρ t • K (u t)⟫ +
      deriv ρ t * ⟪K (u t), u t⟫)) = ∫ t, (‖σ • u' t + (v t + ρ t • K (u t))‖ ^ 2 +
        σ * (deriv ρ t * ⟪K (u t), u t⟫)) := integral_congr_ae (.of_forall fun t => by
    beta_reduce
    rw [norm_add_sq_real (σ • u' t), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hσ,
      real_inner_smul_left]
    ring)
  have hE := h.integrable (f := fun t => ‖u' t‖ ^ 2 + ‖v t + ρ t • K (u t)‖ ^ 2) (by fun_prop)
    fun t h0 h1 h2 => by simp [h0, h1, h2]
  have hT := h.integrable (f := fun t => ‖σ • u' t + (v t + ρ t • K (u t))‖ ^ 2) (by fun_prop)
    fun t h0 h1 h2 => by simp [h0, h1, h2]
  have hR := h.integrable (f := fun t => deriv ρ t * ⟪K (u t), u t⟫) (by fun_prop)
    fun t h0 _ _ => by simp [h0]
  rwa [MeasureTheory.integral_add hE (hi.const_mul σ), integral_const_mul, h2, mul_zero, add_zero,
    MeasureTheory.integral_add hT (hR.const_mul σ), integral_const_mul] at h3

/-- **The two squares bound that of the path** if the operator is bounded below for the times
outside of `(-5, 5)`. -/
theorem integral_norm_sq_le (hρ : Continuous ρ) {c : ℝ}
    (hc : ∀ t, 5 ≤ |t| → ‖u t‖ ≤ c * ‖v t + ρ t • K (u t)‖) :
    ∫ t, ‖u t‖ ^ 2 ≤
      (104 ^ 2 + 2 * c ^ 2) * ∫ t, (‖u' t‖ ^ 2 + ‖v t + ρ t • K (u t)‖ ^ 2) := by
  have hu := h.continuous
  have hu' := h.continuous_deriv
  have hv := h.continuous_image
  have h1 : ∀ t, HasDerivAt (fun t => Real.arctan t * ‖u t‖ ^ 2)
      (1 / (1 + t ^ 2) * ‖u t‖ ^ 2 + Real.arctan t * (2 * ⟪u t, u' t⟫)) t := fun t =>
    (Real.hasDerivAt_arctan t).mul (h.hasDerivAt t).norm_sq
  have h0 : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t => by positivity
  have hi := h.integrable
    (f := fun t => 1 / (1 + t ^ 2) * ‖u t‖ ^ 2 + Real.arctan t * (2 * ⟪u t, u' t⟫))
    (((continuous_const.div (by fun_prop) h0).mul (by fun_prop)).add
      (Real.continuous_arctan.mul (by fun_prop))) fun t h0 h1 _ => by simp [h0]
  have h2 := integral_eq_zero_of_hasDerivAt_of_integrable h1 hi
    (h.integrable (Real.continuous_arctan.mul (by fun_prop)) fun t h0 _ _ => by simp [h0])
  have hE := h.integrable (f := fun t => ‖u' t‖ ^ 2 + ‖v t + ρ t • K (u t)‖ ^ 2) (by fun_prop)
    fun t h0 h1 h2 => by simp [h0, h1, h2]
  have h3 := integral_mono (h.integrable (f := fun t => ‖u t‖ ^ 2) (by fun_prop)
    fun t h0 _ _ => by simp [h0]) ((hE.const_mul (104 ^ 2 + 2 * c ^ 2)).add (hi.const_mul 52))
    fun t => by
      have h4 : |Real.arctan t| ≤ 2 := abs_le.2 ⟨by
        linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_le_four], by
        linarith [Real.arctan_lt_pi_div_two t, Real.pi_le_four]⟩
      have h5 : |Real.arctan t * ⟪u t, u' t⟫| ≤ 2 * (‖u t‖ * ‖u' t‖) := by
        rw [abs_mul]
        exact mul_le_mul h4 (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_two
      have h6 : ‖u t‖ ^ 2 ≤ 26 * (1 / (1 + t ^ 2) * ‖u t‖ ^ 2) +
          c ^ 2 * ‖v t + ρ t • K (u t)‖ ^ 2 := by
        rcases le_total 5 |t| with ht | ht
        · have h7 := pow_le_pow_left₀ (norm_nonneg _) (hc t ht) 2
          rw [mul_pow] at h7
          have : 0 ≤ 26 * (1 / (1 + t ^ 2) * ‖u t‖ ^ 2) := by positivity
          linarith
        · have h7 : 1 ≤ 26 * (1 / (1 + t ^ 2)) := by
            rw [mul_one_div, le_div_iff₀ (by positivity)]
            linarith [sq_le_sq' (neg_le_of_abs_le ht) (le_of_abs_le ht)]
          have h8 := mul_le_mul_of_nonneg_right h7 (sq_nonneg ‖u t‖)
          have : 0 ≤ c ^ 2 * ‖v t + ρ t • K (u t)‖ ^ 2 := by positivity
          linarith
      rw [Pi.add_apply]
      have h7 : 0 ≤ 2 * c ^ 2 * ‖u' t‖ ^ 2 + 104 ^ 2 * ‖v t + ρ t • K (u t)‖ ^ 2 := by positivity
      linarith [(abs_le.1 h5).1, sq_nonneg (‖u t‖ - 104 * ‖u' t‖), sub_sq ‖u t‖ (104 * ‖u' t‖)]
  rwa [integral_add' (hE.const_mul _) (hi.const_mul 52), integral_const_mul, integral_const_mul, h2,
    mul_zero, add_zero] at h3

/-- The path between the times `0` and `t`. -/
theorem norm_sub_sq_le {t : ℝ} (ht : |t| ≤ 5) : ‖u t - u 0‖ ^ 2 ≤ 5 * ∫ s, ‖u' s‖ ^ 2 := by
  have hu' := h.continuous_deriv
  set d := u t - u 0
  have hi := h.integrable (f := fun t => ‖u' t‖ ^ 2) (by fun_prop) fun t _ h1 _ => by simp [h1]
  have h1 : ∫ s in (0)..t, ⟪d, u' s⟫ = ‖d‖ ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => ⟪d, u s⟫)
      (fun s _ => by simpa using (hasDerivAt_const s d).inner ℝ (h.hasDerivAt s))
      ((by fun_prop : Continuous fun s => ⟪d, u' s⟫).intervalIntegrable _ _), ← inner_sub_right,
      real_inner_self_eq_norm_sq]
  have hc : IntegrableOn (fun _ => ‖d‖ ^ 2) (uIoc 0 t) := integrableOn_const (by simp)
  have h2 : ∫ s in uIoc 0 t, ‖⟪d, u' s⟫‖ ≤ ∫ s in uIoc 0 t, (‖d‖ ^ 2 + 25 * ‖u' s‖ ^ 2) / 10 :=
    integral_mono_of_nonneg (.of_forall fun s => norm_nonneg _)
      ((hc.add (hi.integrableOn.const_mul 25)).div_const 10) (.of_forall fun s =>
        (abs_real_inner_le_norm _ _).trans (by nlinarith [two_mul_le_add_sq ‖d‖ (5 * ‖u' s‖)]))
  have h3 : ∫ s in uIoc 0 t, ‖u' s‖ ^ 2 ≤ ∫ s, ‖u' s‖ ^ 2 :=
    setIntegral_le_integral hi (.of_forall fun s => by positivity)
  rw [integral_div, MeasureTheory.integral_add hc (hi.integrableOn.const_mul 25),
    integral_const_mul, setIntegral_const, Measure.real, Real.volume_uIoc, sub_zero,
    ENNReal.toReal_ofReal (abs_nonneg t), smul_eq_mul] at h2
  have h4 := (le_abs_self _).trans
    ((intervalIntegral.norm_integral_le_integral_norm_uIoc (f := fun s => ⟪d, u' s⟫)).trans h2)
  rw [h1] at h4
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖d‖)]

/-- **The term with the derivative of the function of the time**, for a small negative operator. -/
theorem integral_deriv_mul_inner_le (hρ : IsTurn ρ) (hK0 : ∀ x, ⟪K x, x⟫ ≤ 0) {κ : ℝ}
    (hκ : ∀ x, -⟪K x, x⟫ ≤ κ * ‖x‖ ^ 2) (hκ0 : 0 ≤ κ) :
    ∫ t, deriv ρ t * ⟪K (u t), u t⟫ ≤ 4 * -⟪K (u 0), u 0⟫ + 20 * κ * ∫ t, ‖u' t‖ ^ 2 := by
  set m := 2 * -⟪K (u 0), u 0⟫ + 10 * κ * ∫ t, ‖u' t‖ ^ 2
  have hρ' : Continuous (deriv ρ) := hρ.contDiff.continuous_deriv (by simp)
  have hi : Integrable (deriv ρ) := hρ'.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc fun t ht => hρ.deriv_eq_zero ht)
  have h1 : ∫ t, deriv ρ t = -1 - 1 := integral_of_hasDerivAt_of_tendsto
    (fun t => (hρ.contDiff.differentiable (by simp) t).hasDerivAt) hi
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_le_atBot (-5)] with t ht using (hρ.eq_one ht).symm))
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 5] with t ht using (hρ.eq_neg_one ht).symm))
  have h2 : ∫ t, deriv ρ t * ⟪K (u t), u t⟫ ≤ ∫ t, deriv ρ t * -m := by
    have hu := h.continuous
    refine integral_mono (h.integrable (by fun_prop) fun t h0 _ _ => by simp [h0])
      (hi.mul_const _) fun t => ?_
    by_cases ht : t ∈ Icc (-5) 5
    · refine mul_le_mul_of_nonpos_left ?_ hρ.antitone.deriv_nonpos
      have h3 := (hκ (u t - u 0)).trans (mul_le_mul_of_nonneg_left
        (h.norm_sub_sq_le (abs_le.2 ht)) hκ0)
      have h4 := hK0 (u 0 - (u t - u 0))
      have h5 : ⟪K (u t), u t⟫ + ⟪K (u 0 - (u t - u 0)), u 0 - (u t - u 0)⟫ =
          2 * ⟪K (u 0), u 0⟫ + 2 * ⟪K (u t - u 0), u t - u 0⟫ := by
        simp only [map_sub, inner_sub_left, inner_sub_right]
        ring
      linarith
    · rw [hρ.deriv_eq_zero ht, zero_mul, zero_mul]
  rw [integral_mul_const, h1] at h2
  linarith

end IsSymmetricPath

end FurtherProofs.PropertyP
