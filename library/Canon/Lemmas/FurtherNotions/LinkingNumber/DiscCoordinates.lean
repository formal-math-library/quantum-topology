/-
The unit disc swept out by circles that shrink to one of its points.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Polar coordinates of the unit disc about one of its points

For a point `c` of the open unit disc, `FurtherNotions.LinkingNumber.sweep c u s` runs through the open
segment from `c` to the point `e^{is}` of the unit circle when `u` runs through the real line. These
coordinates cover the open disc without `c`, each point once up to periods of the angle, and they
preserve the orientation.
-/

open Complex Metric Set

noncomputable section

namespace FurtherNotions.LinkingNumber

variable {c : ℂ} {u s u' s' : ℝ}

/-- The point at the fraction `sigmoid u` of the way from `c` to the point `e^{is}` of the unit
circle. -/
def sweep (c : ℂ) (u s : ℝ) : ℂ := c + (Real.sigmoid u : ℂ) * (exp (s * I) - c)

/-- The sweep is periodic in the angle. -/
theorem sweep_add_two_pi (c : ℂ) (u s : ℝ) : sweep c u (s + 2 * Real.pi) = sweep c u s := by
  have h : exp (((s + 2 * Real.pi : ℝ) : ℂ) * I) = exp (s * I) := by
    rw [ofReal_add, add_mul, exp_add]
    push_cast
    rw [exp_two_pi_mul_I, mul_one]
  rw [sweep, h, sweep]

/-- The sweep is smooth. -/
theorem contDiff_sweep (c : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : ℝ × ℝ => sweep c p.1 p.2 := by
  have h1 : ContDiff ℝ n fun p : ℝ × ℝ => (Real.sigmoid p.1 : ℂ) :=
    ofRealCLM.contDiff.comp ((contDiff_sigmoid.of_le le_top).comp contDiff_fst)
  have h2 : ContDiff ℝ n fun p : ℝ × ℝ => exp ((p.2 : ℂ) * I) :=
    ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
  exact contDiff_const.add (h1.mul (h2.sub contDiff_const))

/-- The points of the sweep lie in the open disc. -/
theorem norm_sweep_lt (hc : ‖c‖ < 1) (u s : ℝ) : ‖sweep c u s‖ < 1 := by
  have h0 := Real.sigmoid_pos u
  have h1 := Real.sigmoid_lt_one u
  have e : sweep c u s =
      ((1 - Real.sigmoid u : ℝ) : ℂ) * c + (Real.sigmoid u : ℂ) * exp (s * I) := by
    rw [sweep]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_real, norm_real, Real.norm_of_nonneg h0.le,
    Real.norm_of_nonneg (sub_nonneg.2 h1.le), mul_one]
  nlinarith

/-- A point on a ray from a point of the open disc through the unit circle determines where the ray
meets the circle. -/
theorem eq_of_smul_sub_eq (hc : ‖c‖ < 1) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') {e e' : ℂ}
    (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (h : (r : ℂ) * (e - c) = r' * (e' - c)) : r = r' ∧ e = e' := by
  have hn : e.re ^ 2 + e.im ^ 2 = 1 := by
    have := Complex.sq_norm e
    rw [he, normSq_apply] at this
    linarith
  have hn' : e'.re ^ 2 + e'.im ^ 2 = 1 := by
    have := Complex.sq_norm e'
    rw [he', normSq_apply] at this
    linarith
  have hk : c.re ^ 2 + c.im ^ 2 < 1 := by
    have := Complex.sq_norm c
    rw [normSq_apply] at this
    nlinarith [norm_nonneg c]
  have hre := congrArg re h
  have him := congrArg im h
  simp only [re_ofReal_mul, im_ofReal_mul, sub_re, sub_im] at hre him
  have e1 : r' * e'.re = r * e.re + (r' - r) * c.re := by linear_combination -hre
  have e2 : r' * e'.im = r * e.im + (r' - r) * c.im := by linear_combination -him
  have hrr : r = r' := by
    have key : (r' - r) * (r' * (1 - (c.re ^ 2 + c.im ^ 2)) +
        r * ((e.re - c.re) ^ 2 + (e.im - c.im) ^ 2)) = 0 := by
      linear_combination (r' * e'.re + r * e.re + (r' - r) * c.re) * e1 +
        (r' * e'.im + r * e.im + (r' - r) * c.im) * e2 - r' ^ 2 * hn' + r' * r * hn
    have pos : 0 < r' * (1 - (c.re ^ 2 + c.im ^ 2)) +
        r * ((e.re - c.re) ^ 2 + (e.im - c.im) ^ 2) :=
      add_pos_of_pos_of_nonneg (mul_pos hr' (by linarith)) (mul_nonneg hr.le (by positivity))
    rcases mul_eq_zero.1 key with h | h <;> linarith
  subst hrr
  exact ⟨rfl, sub_left_injective (mul_left_cancel₀ (by exact_mod_cast hr.ne') h)⟩

/-- Two points of the sweep agree only if their parameters agree up to a period of the angle. -/
theorem eq_of_sweep_eq (hc : ‖c‖ < 1) (h : sweep c u s = sweep c u' s') :
    u = u' ∧ ∃ m : ℤ, s = s' + m * (2 * Real.pi) := by
  obtain ⟨h1, h2⟩ := eq_of_smul_sub_eq hc (Real.sigmoid_pos u) (Real.sigmoid_pos u')
    (norm_exp_ofReal_mul_I s) (norm_exp_ofReal_mul_I s') (add_left_cancel h)
  refine ⟨Real.sigmoid_injective h1, ?_⟩
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h2
  refine ⟨m, ?_⟩
  have h3 := congrArg im hm
  simpa using h3

/-- The sweep covers the open disc without its centre. -/
theorem exists_sweep_eq (hc : ‖c‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) (hzc : z ≠ c) :
    ∃ u s, sweep c u s = z := by
  have hpos : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hzc)
  have hlt : ‖z - c‖ < 2 := (norm_sub_le _ _).trans_lt (by linarith)
  have hle : (1 : ℝ) ≤ 2 / ‖z - c‖ := by
    rw [le_div_iff₀ hpos]
    linarith
  have hcont : Continuous fun l : ℝ => ‖c + (l : ℂ) * (z - c)‖ := by fun_prop
  obtain ⟨l, hl, hl1⟩ :
      (1 : ℝ) ∈ (fun l : ℝ => ‖c + (l : ℂ) * (z - c)‖) '' Icc 1 (2 / ‖z - c‖) := by
    refine intermediate_value_Icc hle hcont.continuousOn ⟨?_, ?_⟩
    · simpa using hz.le
    · have h2 : ‖((2 / ‖z - c‖ : ℝ) : ℂ) * (z - c)‖ = 2 := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
      have h3 := norm_sub_norm_le (((2 / ‖z - c‖ : ℝ) : ℂ) * (z - c)) (-c)
      rw [sub_neg_eq_add, norm_neg, h2, add_comm] at h3
      show (1 : ℝ) ≤ ‖c + ((2 / ‖z - c‖ : ℝ) : ℂ) * (z - c)‖
      linarith
  simp only at hl1
  have hl0 : 0 < l := by linarith [hl.1]
  have hl2 : 1 < l := by
    refine lt_of_le_of_ne hl.1 fun h => ?_
    rw [← h] at hl1
    simp only [ofReal_one, one_mul, add_sub_cancel] at hl1
    linarith
  obtain ⟨u, hu⟩ : l⁻¹ ∈ range Real.sigmoid := by
    rw [Real.range_sigmoid]
    exact ⟨inv_pos.2 hl0, inv_lt_one_of_one_lt₀ hl2⟩
  refine ⟨u, arg (c + (l : ℂ) * (z - c)), ?_⟩
  have he := norm_mul_exp_arg_mul_I (c + (l : ℂ) * (z - c))
  rw [hl1, ofReal_one, one_mul] at he
  rw [sweep, he, hu, add_sub_cancel_left, ofReal_inv, inv_mul_cancel_left₀, add_sub_cancel]
  exact_mod_cast hl0.ne'

/-- The velocity of a point of the sweep on its ray. -/
theorem hasDerivAt_sweep_left (c : ℂ) (u s : ℝ) :
    HasDerivAt (fun v => sweep c v s)
      ((Real.sigmoid u * (1 - Real.sigmoid u) : ℝ) * (exp (s * I) - c)) u :=
  (((Real.hasDerivAt_sigmoid u).ofReal_comp).mul_const _).const_add _

/-- The velocity of a point of the sweep on its circle. -/
theorem hasDerivAt_sweep_right (c : ℂ) (u s : ℝ) :
    HasDerivAt (fun t => sweep c u t) ((Real.sigmoid u : ℂ) * (exp (s * I) * I)) s := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) (1 * I) s :=
    (hasDerivAt_id s).ofReal_comp.mul_const I
  rw [one_mul] at h1
  exact ((h1.cexp.sub_const c).const_mul _).const_add c

/-- The two velocities of the sweep form a positively oriented frame of the plane. -/
theorem sweep_frame_pos (hc : ‖c‖ < 1) (u s : ℝ) :
    0 < (((Real.sigmoid u * (1 - Real.sigmoid u) : ℝ) * (exp (s * I) - c) : ℂ)).re *
        ((Real.sigmoid u : ℂ) * (exp (s * I) * I)).im -
      (((Real.sigmoid u * (1 - Real.sigmoid u) : ℝ) * (exp (s * I) - c) : ℂ)).im *
        ((Real.sigmoid u : ℂ) * (exp (s * I) * I)).re := by
  set e := exp (s * I) with he
  have hn : e.re ^ 2 + e.im ^ 2 = 1 := by
    have := Complex.sq_norm e
    rw [he, norm_exp_ofReal_mul_I, normSq_apply] at this
    linarith
  have hk : c.re ^ 2 + c.im ^ 2 < 1 := by
    have := Complex.sq_norm c
    rw [normSq_apply] at this
    nlinarith [norm_nonneg c]
  have h0 := Real.sigmoid_pos u
  have h1 := Real.sigmoid_lt_one u
  simp only [re_ofReal_mul, im_ofReal_mul, sub_re, sub_im, mul_I_re, mul_I_im]
  have h2 : 0 < 1 - (c.re * e.re + c.im * e.im) := by
    nlinarith [sq_nonneg (c.re - e.re), sq_nonneg (c.im - e.im)]
  have h3 : 0 < Real.sigmoid u ^ 2 * (1 - Real.sigmoid u) :=
    mul_pos (by positivity) (sub_pos.2 h1)
  refine (mul_pos h3 h2).trans_eq ?_
  linear_combination (-(Real.sigmoid u ^ 2 * (1 - Real.sigmoid u))) * hn

end FurtherNotions.LinkingNumber
