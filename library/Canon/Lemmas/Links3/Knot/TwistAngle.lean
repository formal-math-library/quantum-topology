/-
A loop around the unit circle of the plane in three-space, and its angle.
-/
import Canon.Knot.Torus
import Canon.Lemmas.Knot.TorusKnotSwap

/-!
# A loop around the unit circle

In the coordinates `(‖x‖, t)` of the points `(x, t)` of `ℂ × ℝ` the unit circle of the plane `t = 0`
is the point `(1, 0)`.  The number `‖x‖² + t² - 1 + 2 t i` vanishes at this point only, and its
argument measures the angle around the circle.

## Main results

* `Published3.TwistAngle.eq_zero_of_exp_eq`: a continuous real angle of `e^{iks}` that has period
  `2π` exists for `k = 0` only.
* `Published3.TwistAngle.tendsto_arg`: far away from the circle the angle tends to zero.
* `Published3.TwistAngle.exp_arg_loop`: along the loop `loop` around `(1, 0)` the angle runs once
  around the circle.
* `Published3.TwistAngle.torusKnot_one`: this loop is the torus knot `T(1, 0)` in the 3-sphere, and
  becomes `T(1, q)` when it is turned about the axis `q` times.
-/

open Complex Filter Topology
open scoped Real

noncomputable section

namespace Published3.TwistAngle

/-- A continuous function with equal values at `0` and `2π` that is a real angle of `e^{iks}` at
every `s` exists for `k = 0` only. -/
theorem eq_zero_of_exp_eq {B : ℝ → ℝ} (hB : Continuous B) (hper : B (2 * π) = B 0) {k : ℤ}
    (h : ∀ s, exp (B s * I) = exp (k * s * I)) : k = 0 := by
  by_contra hk
  have hint : ∀ s, ∃ m : ℤ, B s - k * s = m * (2 * π) := by
    intro s
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 (h s)
    refine ⟨m, ?_⟩
    have h1 : ((B s - k * s - m * (2 * π) : ℝ) : ℂ) * I = 0 := by
      push_cast
      linear_combination hm
    have h2 := (mul_eq_zero.1 h1).resolve_right I_ne_zero
    linarith [ofReal_eq_zero.1 h2]
  have hcont : Continuous fun s => (B s - k * s) / (2 * π) := by fun_prop
  -- the quotient has integral values, so it is constant
  have hconst : (B (2 * π) - k * (2 * π)) / (2 * π) = (B 0 - k * 0) / (2 * π) := by
    have h1 : ∀ s, ∃ m : ℤ, (B s - k * s) / (2 * π) = m := fun s => by
      obtain ⟨m, hm⟩ := hint s
      exact ⟨m, by rw [hm, mul_div_assoc, div_self (by positivity), mul_one]⟩
    choose m hm using h1
    have hm' : Continuous m := by
      rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
      exact hcont.congr hm
    have h2 := PreconnectedSpace.constant (inferInstance : PreconnectedSpace ℝ) hm'
      (x := 2 * π) (y := 0)
    rw [hm, hm, h2]
  rw [hper, div_left_inj' (by positivity)] at hconst
  have h1 : (k : ℝ) * (2 * π) = 0 := by linarith
  exact hk (Int.cast_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (by positivity)))

/-- The number of which the angle around the circle is the argument vanishes only on the circle. -/
theorem mk_ne_zero {r t : ℝ} (hr : 0 ≤ r) (h : (r, t) ≠ (1, 0)) :
    (⟨r ^ 2 + t ^ 2 - 1, 2 * t⟩ : ℂ) ≠ 0 := by
  intro h0
  have h1 : r ^ 2 + t ^ 2 - 1 = 0 := congrArg re h0
  have h2 : 2 * t = 0 := congrArg im h0
  have h3 : t = 0 := by linarith
  subst h3
  have h4 : r = 1 := by nlinarith
  exact h (by rw [h4])

/-- Far away from the circle the angle around it tends to zero. -/
theorem tendsto_arg : Tendsto (fun q : ℝ × ℝ => arg ⟨q.1 ^ 2 + q.2 ^ 2 - 1, 2 * q.2⟩)
    (cocompact (ℝ × ℝ)) (𝓝 0) := by
  have hN : Tendsto (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) (cocompact (ℝ × ℝ)) atTop := by
    refine tendsto_atTop_mono (fun q => ?_)
      ((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℝ × ℝ)))
    rw [Function.comp_apply, Prod.norm_def]
    rcases max_choice ‖q.1‖ ‖q.2‖ with h | h <;> rw [h, Real.norm_eq_abs, sq_abs]
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have him : Tendsto (fun q : ℝ × ℝ => 2 * q.2 / (q.1 ^ 2 + q.2 ^ 2)) (cocompact (ℝ × ℝ))
      (𝓝 0) := by
    have h1 := (Real.tendsto_sqrt_atTop.comp hN).inv_tendsto_atTop.const_mul 2
    rw [mul_zero] at h1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hN.eventually_gt_atTop 0] with q hq
    have h2 : |q.2| ≤ √(q.1 ^ 2 + q.2 ^ 2) := Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have h3 := Real.sqrt_pos.2 hq
    change _ ≤ 2 * (√(q.1 ^ 2 + q.2 ^ 2))⁻¹
    rw [norm_div, norm_mul, Real.norm_ofNat, Real.norm_eq_abs, Real.norm_of_nonneg hq.le,
      ← Real.sq_sqrt hq.le, Real.sqrt_sq h3.le]
    field_simp
    exact h2
  have hre : Tendsto (fun q : ℝ × ℝ => 1 - (q.1 ^ 2 + q.2 ^ 2)⁻¹) (cocompact (ℝ × ℝ)) (𝓝 1) := by
    simpa using hN.inv_tendsto_atTop.const_sub 1
  have h1 := (continuousAt_arg (x := ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I) (by simp)).tendsto.comp
    (((continuous_ofReal.tendsto 1).comp hre).add
      (((continuous_ofReal.tendsto 0).comp him).mul_const I))
  rw [ofReal_one, ofReal_zero, zero_mul, add_zero, arg_one] at h1
  refine h1.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0] with q hq
  have h2 : (⟨q.1 ^ 2 + q.2 ^ 2 - 1, 2 * q.2⟩ : ℂ) = (q.1 ^ 2 + q.2 ^ 2 : ℝ) *
      (((1 - (q.1 ^ 2 + q.2 ^ 2)⁻¹ : ℝ) : ℂ) + ((2 * q.2 / (q.1 ^ 2 + q.2 ^ 2) : ℝ) : ℂ) * I) := by
    rw [mk_eq_add_mul_I, mul_add, ← mul_assoc, ← ofReal_mul, ← ofReal_mul, mul_one_sub,
      mul_inv_cancel₀ hq.ne', mul_div_cancel₀ _ hq.ne']
  rw [h2, arg_real_mul _ hq]
  rfl

theorem sqrt_two_sub_sin_pos (s : ℝ) : 0 < √2 - Real.sin s := by
  linarith [Real.sin_le_one s, Real.one_lt_sqrt_two]

/-- A loop around `(1, 0)` in the half-plane of the points `(‖x‖, t)`. -/
def loop (s : ℝ) : ℝ × ℝ :=
  ((√2 - Real.sin s)⁻¹, Real.cos s * (√2 - Real.sin s)⁻¹)

theorem loop_fst_pos (s : ℝ) : 0 < (loop s).1 :=
  inv_pos.2 (sqrt_two_sub_sin_pos s)

theorem continuous_loop : Continuous loop := by
  have h : Continuous fun s : ℝ => (√2 - Real.sin s)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun s => (sqrt_two_sub_sin_pos s).ne'
  exact h.prodMk (Real.continuous_cos.mul h)

theorem loop_two_pi : loop (2 * π) = loop 0 := by
  simp [loop]

/-- At the parameter `s` the angle around the circle is `π / 2 - s`. -/
theorem mk_loop (s : ℝ) : (⟨(loop s).1 ^ 2 + (loop s).2 ^ 2 - 1, 2 * (loop s).2⟩ : ℂ) =
    ((2 * (loop s).1 : ℝ) : ℂ) * exp ((π / 2 - s : ℝ) * I) := by
  have h0 := (sqrt_two_sub_sin_pos s).ne'
  have h1 := Real.sin_sq_add_cos_sq s
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  apply Complex.ext
  · rw [re_ofReal_mul, add_re, re_ofReal_mul, I_re, mul_zero, add_zero, ofReal_re]
    unfold loop
    dsimp only
    field_simp
    linear_combination h1 - h2
  · rw [im_ofReal_mul, add_im, im_ofReal_mul, I_im, mul_one, ofReal_im, zero_add]
    unfold loop
    dsimp only
    ring

theorem loop_ne (s : ℝ) : loop s ≠ (1, 0) := by
  intro h
  have h1 := mk_loop s
  rw [h] at h1
  have h2 : ((2 * 1 : ℝ) : ℂ) * exp ((π / 2 - s : ℝ) * I) = 0 := by
    rw [← h1]
    apply Complex.ext <;> simp
  exact mul_ne_zero (by norm_num) (exp_ne_zero _) h2

/-- At the parameter `s` the angle around the circle is `π / 2 - s`. -/
theorem exp_arg_loop (s : ℝ) :
    exp (arg ⟨(loop s).1 ^ 2 + (loop s).2 ^ 2 - 1, 2 * (loop s).2⟩ * I) =
      exp ((π / 2 - s : ℝ) * I) := by
  have h := norm_mul_exp_arg_mul_I (exp ((π / 2 - s : ℝ) * I))
  rw [norm_exp_ofReal_mul_I, ofReal_one, one_mul] at h
  rw [mk_loop, arg_real_mul _ (by linarith [loop_fst_pos s]), h]

/-- The loop, turned about the axis by the angle `q s`, is the torus knot `T(1, q)` of the 3-sphere.
-/
theorem torusKnot_one (q : ℤ) (h : Int.gcd 1 q = 1) (s : ℝ) :
    Knot.torusKnot 1 q h 0 s = Knot.stereoInv !₂[(exp ((q * s : ℝ) * I) * (loop s).1).re,
      (exp ((q * s : ℝ) * I) * (loop s).1).im, (loop s).2] := by
  have h0 := sqrt_two_sub_sin_pos s
  have h1 := Real.sin_sq_add_cos_sq s
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hre : (exp ((q * s : ℝ) * I) * (loop s).1).re = (loop s).1 * Real.cos (q * s) := by
    rw [mul_comm, re_ofReal_mul, exp_ofReal_mul_I_re]
  have him : (exp ((q * s : ℝ) * I) * (loop s).1).im = (loop s).1 * Real.sin (q * s) := by
    rw [mul_comm, im_ofReal_mul, exp_ofReal_mul_I_im]
  have hN : ‖(!₂[(loop s).1 * Real.cos (q * s), (loop s).1 * Real.sin (q * s), (loop s).2] :
      EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 + 2 * Real.sin s * (√2 - Real.sin s)⁻¹ := by
    rw [Knot.norm_sq_eq_sum_three]
    change ((loop s).1 * Real.cos (q * s)) ^ 2 + ((loop s).1 * Real.sin (q * s)) ^ 2 +
      (loop s).2 ^ 2 = _
    have h3 : ((loop s).1 * Real.cos (q * s)) ^ 2 + ((loop s).1 * Real.sin (q * s)) ^ 2 =
        (loop s).1 ^ 2 := by
      linear_combination (loop s).1 ^ 2 * Real.sin_sq_add_cos_sq (q * s)
    rw [h3]
    unfold loop
    dsimp only
    field_simp
    linear_combination h1 - h2
  have hD : (1 + 2 * Real.sin s * (√2 - Real.sin s)⁻¹) + 1 = 2 * √2 * (√2 - Real.sin s)⁻¹ := by
    field_simp
    ring
  apply Subtype.ext
  rw [Knot.coe_torusKnot, Int.cast_one, one_mul, hre, him, Knot.stereoInv_apply, hN, hD]
  ext i
  fin_cases i
  · change 1 / √2 * Real.cos (q * s) = 2 * ((√2 - Real.sin s)⁻¹ * Real.cos (q * s)) / _
    field_simp
  · change 1 / √2 * Real.sin (q * s) = 2 * ((√2 - Real.sin s)⁻¹ * Real.sin (q * s)) / _
    field_simp
  · change 1 / √2 * Real.cos s = 2 * (Real.cos s * (√2 - Real.sin s)⁻¹) / _
    field_simp
  · change 1 / √2 * Real.sin s = (1 + 2 * Real.sin s * (√2 - Real.sin s)⁻¹ - 1) / _
    field_simp
    ring

end Published3.TwistAngle
