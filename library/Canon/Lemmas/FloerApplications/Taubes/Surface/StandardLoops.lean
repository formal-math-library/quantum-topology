/-
The index of a turning antilinear loop.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.LoopIndex

/-!
# Turning antilinear loops

The loop `r exp (2πi l t) z̄` has the index `l` if `r` is large: its flow stretches a line, which
turns by `l / 2`.

## Main result

* `FarFloer.Taubes.hasLoopIndex_conj`
-/

open Complex EmbeddedContact.Ends Manifold3
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

/-- **The turning antilinear loop** which turns `l` times has the index `l`. -/
theorem hasLoopIndex_conj (l : ℤ) {r : ℝ} (hr : Real.pi * |l| < r) :
    HasLoopIndex (fun t => (r * exp (2 * Real.pi * l * t * I)) • (conjCLE : ℂ →L[ℝ] ℂ)) l := by
  set A : ℝ → ℂ →L[ℝ] ℂ := fun t => (r * exp (2 * Real.pi * l * t * I)) • (conjCLE : ℂ →L[ℝ] ℂ)
  have hAz (t : ℝ) (z : ℂ) : A t z = r * exp (2 * Real.pi * l * t * I) * conj z := rfl
  have hexp (t : ℝ) : exp (2 * Real.pi * l * (t + 1 : ℝ) * I) = exp (2 * Real.pi * l * t * I) := by
    have h1 : 2 * Real.pi * l * (t + 1 : ℝ) * I =
        2 * Real.pi * l * t * I + l * (2 * Real.pi * I) := by
      push_cast
      ring
    rw [h1, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hA : IsSymmetricLoop A := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => (r * exp (2 * Real.pi * l * t * I) : ℂ) :=
      contDiff_const.mul ((contDiff_const.mul ofRealCLM.contDiff).mul contDiff_const).cexp
    refine ⟨h1.smul contDiff_const, fun t => ?_, fun t v w => ?_⟩
    · simp only [A, hexp]
    · rw [hAz, hAz, Complex.inner, Complex.inner, ← conj_re]
      congr 1
      simp only [map_mul, conj_conj]
      ring
  obtain ⟨Φ, h0, hΦ⟩ := exists_linearFlow hA.contDiff.continuous
  -- the stretched line
  have hr0 : 0 < r := (by positivity : 0 ≤ Real.pi * |l|).trans_lt hr
  obtain ⟨s, hs, hsr⟩ : ∃ s : ℝ, 0 < s ∧ ‖(s + Real.pi * l * I : ℂ)‖ = r := by
    have h1 : 0 < r ^ 2 - (Real.pi * l) ^ 2 := by
      have h2 : (Real.pi * l) ^ 2 < r ^ 2 := by
        rw [sq_lt_sq, abs_of_pos hr0, abs_mul, abs_of_pos Real.pi_pos, ← Int.cast_abs]
        exact hr
      linarith
    refine ⟨√(r ^ 2 - (Real.pi * l) ^ 2), Real.sqrt_pos.2 h1, ?_⟩
    have h2 := norm_add_mul_I (√(r ^ 2 - (Real.pi * l) ^ 2)) (Real.pi * l)
    rw [Real.sq_sqrt h1.le, sub_add_cancel, Real.sqrt_sq hr0.le] at h2
    exact_mod_cast h2
  obtain ⟨w, hw, hw'⟩ : ∃ w : ℂ, ‖w‖ = 1 ∧ (s + Real.pi * l * I) * w = I * r * conj w := by
    have h1 : (s + Real.pi * l * I : ℂ) ≠ 0 := norm_pos_iff.1 (hsr ▸ hr0)
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (I * r / (s + Real.pi * l * I)) two_pos
    have h2 : ‖w‖ = 1 := by
      have h3 := congrArg norm hw
      rw [norm_pow, norm_div, hsr, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hr0.le,
        div_self hr0.ne'] at h3
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).1 h3
    refine ⟨w, h2, ?_⟩
    have h3 : w * conj w = 1 := by rw [mul_conj, normSq_eq_norm_sq, h2]; simp
    rw [eq_div_iff h1] at hw
    linear_combination conj w * hw - (s + Real.pi * l * I) * w * h3
  have hΦw (t : ℝ) : Φ t w = exp ((s + Real.pi * l * I) * t) * w := by
    have h1 (t : ℝ) : HasDerivAt (fun t : ℝ => exp ((s + Real.pi * l * I) * t) * w)
        (I * A t (exp ((s + Real.pi * l * I) * t) * w)) t := by
      have h2 : HasDerivAt (fun t : ℝ => (s + Real.pi * l * I) * t) (s + Real.pi * l * I) t := by
        simpa using (ofRealCLM.hasDerivAt (x := t)).const_mul (s + Real.pi * l * I)
      refine (h2.cexp.mul_const w).congr_deriv ?_
      have h3 : conj (exp ((s + Real.pi * l * I) * t)) * exp (2 * Real.pi * l * t * I) =
          exp ((s + Real.pi * l * I) * t) := by
        rw [← exp_conj, ← exp_add]
        congr 1
        simp only [map_mul, map_add, conj_ofReal, conj_I, map_intCast]
        ring
      rw [hAz, map_mul]
      linear_combination exp ((s + Real.pi * l * I) * t) * hw' - I * r * conj w * h3
    have h2 := congrFun (eq_zero_of_apply_eq_zero (μ := 0) (t := 0) hA (x := fun t => Φ t w -
      exp ((s + Real.pi * l * I) * t) * w) (fun t => ((hasDerivAt_flow_apply hΦ w t).fun_sub
        (h1 t)).congr_deriv (by simp [mul_sub])) (by simp [h0])) t
    exact sub_eq_zero.1 h2
  have hturn : turns Φ 1 w = l / 2 := by
    rw [turns_eq zero_le_one (φ := fun t => arg w + Real.pi * l * t) (by fun_prop) fun t _ =>
      ⟨Real.exp (s * t), Real.exp_pos _, ?_⟩]
    · field_simp
      ring
    · rw [hΦw]
      nth_rw 1 [← norm_mul_exp_arg_mul_I w, hw, ofReal_one, one_mul, ← exp_add]
      rw [ofReal_exp, ← exp_add]
      congr 1
      push_cast
      ring
  have hw0 : w ≠ 0 := norm_pos_iff.1 (hw ▸ one_pos)
  have hmem := turns_mem_Icc hA h0 hΦ hw0
  have hlt := maxTurns_lt hA h0 hΦ
  rw [hturn] at hmem
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' l
  · have h1 : IsNondegeneratePotential A := by
      refine (isNondegeneratePotential_iff_fixed hA h0 hΦ).2 fun v hv => ?_
      have hs1 : Real.exp s ≠ 1 := fun h => hs.ne' (Real.exp_eq_one_iff s |>.1 h)
      have h2 : Φ 1 w = Real.exp s • w := by
        have h3 : (s + Real.pi * (2 * k : ℤ) * I) * (1 : ℝ) = s + k * (2 * Real.pi * I) := by
          push_cast
          ring
        rw [hΦw, h3, exp_add, exp_int_mul_two_pi_mul_I, mul_one, real_smul, ofReal_exp]
      have h3 := cross_map (Φ 1 : ℂ →ₗ[ℝ] ℂ) v w
      rw [det_flow hA h0 hΦ, one_mul, ContinuousLinearMap.coe_coe, hv, h2, cross, cross,
        real_smul, mul_left_comm, im_ofReal_mul] at h3
      have h4 : (conj v * w).im = 0 := by
        by_contra h4
        exact hs1 (mul_right_cancel₀ h4 (h3.trans (one_mul _).symm))
      -- the vector is a multiple of the stretched one
      have h5 : v = (conj v * w).re • w := by
        have h6 : conj v * w = v * conj w := by
          rw [← conj_eq_iff_im.2 h4, map_mul, conj_conj]
        have h7 : ((conj v * w).re : ℂ) = conj v * w := conj_eq_iff_re.1 (conj_eq_iff_im.2 h4)
        have h8 : conj w * w = 1 := by rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, hw]; simp
        rw [real_smul, h7, h6, mul_assoc, h8, mul_one]
      rw [h5, map_smul, h2, smul_comm, ← h5] at hv
      by_contra h6
      exact hs1 (smul_left_injective ℝ h6 (hv.trans (one_smul ℝ v).symm))
    have h2 := (isNondegeneratePotential_iff_turns hA h0 hΦ).1 h1 k
    push_cast at hmem
    rw [mul_div_cancel_left₀ _ two_ne_zero] at hmem
    exact (hasLoopIndex_even_iff hA h0 hΦ).2 ⟨hmem.1.lt_of_ne h2.1, hmem.2.lt_of_ne h2.2.symm⟩
  · push_cast at hmem
    exact (hasLoopIndex_odd_iff hA h0 hΦ).2 ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

end FarFloer.Taubes
