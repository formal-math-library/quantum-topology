import Mathlib

/-!
# The angle margin of the one-query reduction to the Jones polynomial of a plat closure

The reduction of a bounded-error quantum computation to an additive approximation of the Jones
polynomial reads the acceptance probability `P` of the computation off a complex number near
`ω r z`, where `z = (1 - P) + e P` lies on the chord from `1` to a point `e` of the unit circle,
`r > 0` is a known scale and `ω` is an unknown root of unity of order dividing `4k`.  Raising to
the power `4k` removes `ω`.  This file chooses `e` with rational real and imaginary parts so that
the sign of the real part of the power tells `P ≥ 2/3` from `P ≤ 1/3`, with a margin for the error
of the approximation.

With `t = 3 / (8k)` the point is `e = ((1 - t²) + 2 t i) / (1 + t²)`, of argument `2 arctan t`,
and `z = (1 + t i) (1 + (2P - 1) t i) / (1 + t²)` has argument `arctan t + arctan ((2P - 1) t)`.
Multiplied by `4k` this argument is at most `1` for `P ≤ 1/3` and between `119/64` and `3` for
`P ≥ 2/3`, so the cosine is at least `1/2` in the first case and at most `-1/4` in the second.

## Main definitions

* `JonesApproximation.marginPhase k`: the point `e = ((64k² - 9) + 48k i) / (64k² + 9)`.

## Main results

* `Complex.one_add_mul_I_pow_two_mul`: the polar form of `(1 + x i) ^ (2n)`.
* `Real.mul_one_sub_sq_div_two_le_arctan`: `x (1 - x²/2) ≤ arctan x` for `x ≥ 0`.
* `Complex.norm_pow_sub_pow_le_mul`: `‖x ^ n - y ^ n‖ ≤ n ‖x - y‖ M ^ (n - 1)` for complex numbers
  of norm at most `M`.
* `JonesApproximation.norm_marginPhase`, `JonesApproximation.marginPhase_eq_ratCast`: the point
  `e` has norm one and rational coordinates.
* `JonesApproximation.chord_marginPhase_pow_re`: the real part of `z ^ (4k)` in polar form.
* `JonesApproximation.re_pow_neg_and_pos_of_norm_sub_le`: if `‖u - ω r z‖ ≤ r / (40k)` then
  the real part of `u ^ (4k)` is negative for `P ≥ 2/3` and positive for `P ≤ 1/3`.
-/

namespace Complex

/-- The polar form of a complex number with real part one: `1 + x i = √(1 + x²) e^{i arctan x}`. -/
theorem one_add_mul_I_eq_sqrt_mul_exp (x : ℝ) :
    (1 + x * I : ℂ) = (Real.sqrt (1 + x ^ 2) : ℂ) * exp ((Real.arctan x : ℂ) * I) := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan]
  have h : (0 : ℝ) < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h' : (Real.sqrt (1 + x ^ 2) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  push_cast
  field_simp

/-- The polar form of an even power: `(1 + x i) ^ (2n) = (1 + x²) ^ n e^{2n i arctan x}`. -/
theorem one_add_mul_I_pow_two_mul (x : ℝ) (n : ℕ) :
    (1 + x * I : ℂ) ^ (2 * n) =
      (((1 + x ^ 2) ^ n : ℝ) : ℂ) * exp (((2 * n * Real.arctan x : ℝ) : ℂ) * I) := by
  rw [one_add_mul_I_eq_sqrt_mul_exp, mul_pow, ← exp_nat_mul, pow_mul, ← ofReal_pow,
    Real.sq_sqrt (by positivity)]
  push_cast
  ring_nf

/-- A difference of powers: `‖x ^ n - y ^ n‖ ≤ n ‖x - y‖ M ^ (n - 1)` for complex numbers of norm
at most `M`. -/
theorem norm_pow_sub_pow_le_mul {x y : ℂ} {M : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ n * ‖x - y‖ * M ^ (n - 1) := by
  have hM : 0 ≤ M := (norm_nonneg x).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · have h1 : x ^ (n + 1 + 1) - y ^ (n + 1 + 1) =
          x ^ (n + 1) * (x - y) + (x ^ (n + 1) - y ^ (n + 1)) * y := by ring
      have h2 : ‖x ^ (n + 1)‖ ≤ M ^ (n + 1) := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg x) hx _
      calc ‖x ^ (n + 1 + 1) - y ^ (n + 1 + 1)‖
          ≤ ‖x ^ (n + 1) * (x - y)‖ + ‖(x ^ (n + 1) - y ^ (n + 1)) * y‖ := by
            rw [h1]
            exact norm_add_le _ _
        _ ≤ M ^ (n + 1) * ‖x - y‖ + ((n + 1 : ℕ) * ‖x - y‖ * M ^ (n + 1 - 1)) * M := by
            rw [norm_mul, norm_mul]
            gcongr
        _ = ((n + 1 + 1 : ℕ)) * ‖x - y‖ * M ^ (n + 1 + 1 - 1) := by
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            ring

end Complex

namespace Real

/-- A lower bound for the arc tangent: `x (1 - x²/2) ≤ arctan x` for `x ≥ 0`. -/
theorem mul_one_sub_sq_div_two_le_arctan {x : ℝ} (hx0 : 0 ≤ x) :
    x * (1 - x ^ 2 / 2) ≤ arctan x := by
  have hy0 : 0 ≤ arctan x := arctan_nonneg.mpr hx0
  have hyx : arctan x ≤ x := by
    have h := le_tan hy0 (arctan_lt_pi_div_two x)
    rwa [tan_arctan] at h
  have hc := one_sub_sq_div_two_le_cos (x := arctan x)
  have hs : sin (arctan x) ≤ arctan x := sin_le hy0
  have hcpos : 0 < cos (arctan x) := cos_arctan_pos x
  have htan : sin (arctan x) = x * cos (arctan x) := by
    have h := tan_arctan x
    rw [tan_eq_sin_div_cos, div_eq_iff hcpos.ne'] at h
    exact h
  nlinarith [mul_le_mul_of_nonneg_left hc hx0, mul_nonneg hx0 (sq_nonneg x),
    mul_nonneg hx0 (sub_nonneg.mpr (pow_le_pow_left₀ hy0 hyx 2))]

end Real

namespace JonesApproximation

open Complex

/-- The powers of a point of the chord from `1` to `e = ((1 - t²) + 2 t i) / (1 + t²)`: the real
part of `((1 - P) + e P) ^ (2n)` is `((1 + (2P - 1)² t²) / (1 + t²)) ^ n` times the cosine of
`2n (arctan t + arctan ((2P - 1) t))`. -/
theorem chord_pow_two_mul_re (t P : ℝ) (n : ℕ) :
    ((((1 - P : ℝ) : ℂ) + (⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩ : ℂ) * (P : ℝ))
        ^ (2 * n)).re =
      ((1 + ((2 * P - 1) * t) ^ 2) / (1 + t ^ 2)) ^ n *
        Real.cos (2 * n * (Real.arctan t + Real.arctan ((2 * P - 1) * t))) := by
  have h1 : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have h2 : (1 + (t : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1
  have hz : (((1 - P : ℝ) : ℂ) + (⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩ : ℂ) * (P : ℝ))
      = (1 + t * I) * (1 + ((2 * P - 1) * t : ℝ) * I) / ((1 + t ^ 2 : ℝ) : ℂ) := by
    rw [mk_eq_add_mul_I]
    push_cast
    field_simp
    linear_combination (-(2 * (P : ℂ) - 1) * (t : ℂ) ^ 2) * I_sq
  have key : (((1 - P : ℝ) : ℂ) + (⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩ : ℂ) * (P : ℝ))
        ^ (2 * n) = ((((1 + ((2 * P - 1) * t) ^ 2) / (1 + t ^ 2)) ^ n : ℝ) : ℂ) *
        exp (((2 * n * (Real.arctan t + Real.arctan ((2 * P - 1) * t)) : ℝ) : ℂ) * I) := by
    rw [hz, div_pow, mul_pow, one_add_mul_I_pow_two_mul, one_add_mul_I_pow_two_mul,
      show (((2 * n * (Real.arctan t + Real.arctan ((2 * P - 1) * t)) : ℝ) : ℂ) * I) =
        ((2 * n * Real.arctan t : ℝ) : ℂ) * I +
          ((2 * n * Real.arctan ((2 * P - 1) * t) : ℝ) : ℂ) * I
        by push_cast; ring, Complex.exp_add, pow_mul]
    push_cast
    rw [div_pow]
    field_simp
    rw [← pow_mul, ← pow_mul, mul_comm n 2, mul_comm]
  rw [key, re_ofReal_mul, exp_ofReal_mul_I_re]

/-- The point `((64k² - 9) + 48k i) / (64k² + 9)` of the unit circle, which is
`((1 - t²) + 2 t i) / (1 + t²)` for `t = 3 / (8k)`: the phase that the reduction to the Jones
polynomial puts on the accepting states. -/
noncomputable def marginPhase (k : ℕ) : ℂ :=
  ⟨(64 * (k : ℝ) ^ 2 - 9) / (64 * (k : ℝ) ^ 2 + 9), 48 * (k : ℝ) / (64 * (k : ℝ) ^ 2 + 9)⟩

/-- The phase has rational real and imaginary parts. -/
theorem marginPhase_eq_ratCast (k : ℕ) :
    marginPhase k = (((64 * (k : ℚ) ^ 2 - 9) / (64 * (k : ℚ) ^ 2 + 9) : ℚ) : ℂ) +
      ((48 * (k : ℚ) / (64 * (k : ℚ) ^ 2 + 9) : ℚ) : ℂ) * I := by
  rw [marginPhase, mk_eq_add_mul_I]
  push_cast
  rfl

/-- The phase in terms of `t = 3 / (8k)`: it is `((1 - t²) + 2 t i) / (1 + t²)`. -/
theorem marginPhase_eq (k : ℕ) (hk : 0 < k) :
    marginPhase k = ⟨(1 - (3 / (8 * (k : ℝ))) ^ 2) / (1 + (3 / (8 * (k : ℝ))) ^ 2),
      2 * (3 / (8 * (k : ℝ))) / (1 + (3 / (8 * (k : ℝ))) ^ 2)⟩ := by
  have hK : (0 : ℝ) < k := by exact_mod_cast hk
  rw [marginPhase]
  congr 1
  · field_simp
    ring
  · field_simp
    ring

/-- The phase lies on the unit circle. -/
theorem norm_marginPhase (k : ℕ) : ‖marginPhase k‖ = 1 := by
  have h : (0 : ℝ) < 64 * (k : ℝ) ^ 2 + 9 := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, normSq_apply, marginPhase]
  field_simp
  ring

/-- The real part of the power `4k` of the point `z = (1 - P) + e P` of the chord from `1` to the
phase `e`, in polar form, with `t = 3 / (8k)`. -/
theorem chord_marginPhase_pow_re (k : ℕ) (hk : 0 < k) (P : ℝ) :
    ((((1 - P : ℝ) : ℂ) + marginPhase k * (P : ℝ)) ^ (4 * k)).re =
      ((1 + ((2 * P - 1) * (3 / (8 * (k : ℝ)))) ^ 2) / (1 + (3 / (8 * (k : ℝ))) ^ 2)) ^ (2 * k) *
        Real.cos (4 * k * (Real.arctan (3 / (8 * (k : ℝ))) +
          Real.arctan ((2 * P - 1) * (3 / (8 * (k : ℝ)))))) := by
  have h := chord_pow_two_mul_re (3 / (8 * (k : ℝ))) P (2 * k)
  rw [marginPhase_eq k hk, show 4 * k = 2 * (2 * k) by ring, h]
  push_cast
  ring_nf

/-- The modulus of the power `4k` of a point of the chord is between `23/32` and `1`. -/
theorem chordRadial_bounds {k : ℕ} {t P : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 3 / 8)
    (hkt : (k : ℝ) * t = 3 / 8) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) :
    23 / 32 ≤ ((1 + ((2 * P - 1) * t) ^ 2) / (1 + t ^ 2)) ^ (2 * k) ∧
      ((1 + ((2 * P - 1) * t) ^ 2) / (1 + t ^ 2)) ^ (2 * k) ≤ 1 := by
  constructor
  · have h1 : 1 + (-(t ^ 2)) ≤ (1 + ((2 * P - 1) * t) ^ 2) / (1 + t ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((2 * P - 1) * t), sq_nonneg (t ^ 2)]
    have h2 : 0 ≤ 1 + (-(t ^ 2)) := by nlinarith
    have h3 := one_add_mul_le_pow (a := -(t ^ 2)) (by nlinarith) (2 * k)
    have h4 : (1 + (-(t ^ 2))) ^ (2 * k) ≤ ((1 + ((2 * P - 1) * t) ^ 2) / (1 + t ^ 2)) ^ (2 * k) :=
      pow_le_pow_left₀ h2 h1 _
    have h5 : ((2 * k : ℕ) : ℝ) * (-(t ^ 2)) = -(2 * ((k : ℝ) * t) * t) := by push_cast; ring
    rw [h5, hkt] at h3
    linarith
  · apply pow_le_one₀ (by positivity)
    rw [div_le_one (by positivity)]
    nlinarith [mul_nonneg hP0 (sub_nonneg.mpr hP1), sq_nonneg t]

/-- For `P ≥ 2/3` the argument of the power `4k` of the point of the chord is between `119/64`
and `3`, so that its cosine is at most `-1/4`. -/
theorem cos_chordAngle_le {k : ℕ} {t P : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 3 / 8)
    (hkt : (k : ℝ) * t = 3 / 8) (hP : 2 / 3 ≤ P) (hP1 : P ≤ 1) :
    Real.cos (4 * k * (Real.arctan t + Real.arctan ((2 * P - 1) * t))) ≤ -(1 / 4) := by
  have hx0 : t / 3 ≤ (2 * P - 1) * t := by nlinarith
  have hx1 : (2 * P - 1) * t ≤ t := by nlinarith
  have ha1 := Real.mul_one_sub_sq_div_two_le_arctan ht0.le
  have ha2 := Real.mul_one_sub_sq_div_two_le_arctan (x := t / 3) (by positivity)
  have ha3 : Real.arctan (t / 3) ≤ Real.arctan ((2 * P - 1) * t) :=
    Real.arctan_le_arctan_iff.mpr hx0
  have ha4 : Real.arctan ((2 * P - 1) * t) ≤ Real.arctan t := Real.arctan_le_arctan_iff.mpr hx1
  have ha5 : Real.arctan t ≤ t := by
    have h := Real.le_tan (Real.arctan_nonneg.mpr ht0.le) (Real.arctan_lt_pi_div_two t)
    rwa [Real.tan_arctan] at h
  have hk0 : (0 : ℝ) ≤ 4 * k := by positivity
  have hlow : 119 / 64 ≤ 4 * k * (Real.arctan t + Real.arctan ((2 * P - 1) * t)) := by
    have h1 : t * (119 / 128) ≤ Real.arctan t := by nlinarith
    have h2 : t / 3 * (119 / 128) ≤ Real.arctan (t / 3) := by nlinarith
    have h3 : 4 * (k : ℝ) * (t * (119 / 128) + t / 3 * (119 / 128)) = 119 / 64 := by
      linear_combination (119 / 24 : ℝ) * hkt
    rw [← h3]
    exact mul_le_mul_of_nonneg_left (by linarith) hk0
  have hupp : 4 * k * (Real.arctan t + Real.arctan ((2 * P - 1) * t)) ≤ 3 := by
    have h3 : 4 * (k : ℝ) * (t + t) = 3 := by linear_combination (8 : ℝ) * hkt
    rw [← h3]
    exact mul_le_mul_of_nonneg_left (by linarith) hk0
  have h1 : Real.cos (4 * k * (Real.arctan t + Real.arctan ((2 * P - 1) * t))) ≤
      Real.cos (119 / 64) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three]) hlow
  have h2 : Real.cos (119 / 64) = 2 * Real.cos (119 / 128) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    norm_num
  have h3 := Real.cos_bound (x := 119 / 128) (by rw [abs_of_nonneg] <;> norm_num)
  rw [abs_le, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 119 / 128)] at h3
  have h4 : 0 ≤ Real.cos (119 / 128) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have h5 : Real.cos (119 / 128) ≤ 612 / 1000 := by
    have := h3.2
    norm_num at this ⊢
    linarith
  nlinarith

/-- For `P ≤ 1/3` the argument of the power `4k` of the point of the chord is between `0` and
`1`, so that its cosine is at least `1/2`. -/
theorem le_cos_chordAngle {k : ℕ} {t P : ℝ} (ht0 : 0 < t)
    (hkt : (k : ℝ) * t = 3 / 8) (hP0 : 0 ≤ P) (hP : P ≤ 1 / 3) :
    1 / 2 ≤ Real.cos (4 * k * (Real.arctan t + Real.arctan ((2 * P - 1) * t))) := by
  have hx0 : -t ≤ (2 * P - 1) * t := by nlinarith
  have hx1 : (2 * P - 1) * t ≤ -(t / 3) := by nlinarith
  have hden : 1 ≤ 1 - t * ((2 * P - 1) * t) := by nlinarith
  have hadd : Real.arctan t + Real.arctan ((2 * P - 1) * t) =
      Real.arctan ((t + (2 * P - 1) * t) / (1 - t * ((2 * P - 1) * t))) :=
    Real.arctan_add (by nlinarith)
  have hq0 : 0 ≤ (t + (2 * P - 1) * t) / (1 - t * ((2 * P - 1) * t)) :=
    div_nonneg (by linarith) (by linarith)
  have hq1 : (t + (2 * P - 1) * t) / (1 - t * ((2 * P - 1) * t)) ≤ 2 * t / 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hθ0 : 0 ≤ Real.arctan t + Real.arctan ((2 * P - 1) * t) := by
    rw [hadd]
    exact Real.arctan_nonneg.mpr hq0
  have hθ1 : Real.arctan t + Real.arctan ((2 * P - 1) * t) ≤ 2 * t / 3 := by
    rw [hadd]
    have h := Real.le_tan (Real.arctan_nonneg.mpr hq0) (Real.arctan_lt_pi_div_two _)
    rw [Real.tan_arctan] at h
    exact h.trans hq1
  have hk0 : (0 : ℝ) ≤ 4 * k := by positivity
  have hupp : 4 * k * (Real.arctan t + Real.arctan ((2 * P - 1) * t)) ≤ 1 := by
    have h3 : 4 * (k : ℝ) * (2 * t / 3) = 1 := by linear_combination (8 / 3 : ℝ) * hkt
    exact (mul_le_mul_of_nonneg_left hθ1 hk0).trans h3.le
  have hlow : 0 ≤ 4 * k * (Real.arctan t + Real.arctan ((2 * P - 1) * t)) := mul_nonneg hk0 hθ0
  have h := Real.one_sub_sq_div_two_le_cos
    (x := 4 * k * (Real.arctan t + Real.arctan ((2 * P - 1) * t)))
  nlinarith

/-- The powers `4k` of two complex numbers at distance at most `1 / (40k)`, one of them of norm
at most one, are at distance at most `1/9`. -/
theorem norm_pow_sub_pow_le_one_ninth {k : ℕ} (hk : 0 < k) {v z : ℂ} (hz : ‖z‖ ≤ 1)
    (hvz : ‖v - z‖ ≤ 1 / (40 * k)) : ‖v ^ (4 * k) - z ^ (4 * k)‖ ≤ 1 / 9 := by
  have hK0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hε0 : (0 : ℝ) < 1 / (40 * k) := by positivity
  have hv1 : ‖v‖ ≤ 1 + 1 / (40 * k) := by
    calc ‖v‖ = ‖z + (v - z)‖ := by ring_nf
      _ ≤ ‖z‖ + ‖v - z‖ := norm_add_le _ _
      _ ≤ 1 + 1 / (40 * k) := add_le_add hz hvz
  have h1 := Complex.norm_pow_sub_pow_le_mul hv1 (hz.trans (by linarith)) (4 * k)
  have h2 : (1 + 1 / (40 * (k : ℝ))) ^ (4 * k - 1) ≤ 10 / 9 := by
    calc (1 + 1 / (40 * (k : ℝ))) ^ (4 * k - 1) ≤ (1 + 1 / (40 * (k : ℝ))) ^ (4 * k) :=
          pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
      _ ≤ Real.exp (1 / (40 * (k : ℝ))) ^ (4 * k) :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (1 / (40 * (k : ℝ)))]) _
      _ = Real.exp (1 / 10) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          field_simp
          norm_num
      _ ≤ 10 / 9 := by
          have h := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 10) (by norm_num)
            (by norm_num)
          norm_num at h ⊢
          exact h.le
  calc ‖v ^ (4 * k) - z ^ (4 * k)‖
      ≤ (4 * k : ℕ) * ‖v - z‖ * (1 + 1 / (40 * (k : ℝ))) ^ (4 * k - 1) := h1
    _ ≤ (4 * k : ℕ) * (1 / (40 * k)) * (10 / 9) := by gcongr
    _ = 1 / 9 := by
        push_cast
        field_simp
        norm_num

/-- The angle margin.  Let `e` be the phase `marginPhase k`, let `z = (1 - P) + e P` with
`0 ≤ P ≤ 1`, let `ω` be a complex number with `ω ^ (4k) = 1` and let `r > 0`.  If `u` is at
distance at most `r / (40k)` from `ω r z`, then the real part of `u ^ (4k)` is negative when
`P ≥ 2/3` and positive when `P ≤ 1/3`. -/
theorem re_pow_neg_and_pos_of_norm_sub_le (k : ℕ) (hk : 0 < k) {P r : ℝ} (hP0 : 0 ≤ P)
    (hP1 : P ≤ 1) (hr : 0 < r) {ω u : ℂ} (hω : ω ^ (4 * k) = 1)
    (hu : ‖u - ω * r * ((1 - P : ℝ) + marginPhase k * (P : ℝ))‖ ≤ r / (40 * k)) :
    (2 / 3 ≤ P → (u ^ (4 * k)).re < 0) ∧ (P ≤ 1 / 3 → 0 < (u ^ (4 * k)).re) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have ht0 : (0 : ℝ) < 3 / (8 * (k : ℝ)) := by positivity
  have hkt : (k : ℝ) * (3 / (8 * (k : ℝ))) = 3 / 8 := by field_simp
  have ht1 : 3 / (8 * (k : ℝ)) ≤ 3 / 8 := by nlinarith
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ((1 - P : ℝ) : ℂ) + marginPhase k * (P : ℝ) := ⟨_, rfl⟩
  rw [← hz] at hu
  -- the norm of the unperturbed point
  have hz1 : ‖z‖ ≤ 1 := by
    rw [hz]
    calc ‖((1 - P : ℝ) : ℂ) + marginPhase k * (P : ℝ)‖
        ≤ ‖((1 - P : ℝ) : ℂ)‖ + ‖marginPhase k * (P : ℝ)‖ := norm_add_le _ _
      _ = 1 := by
          rw [norm_mul, norm_marginPhase, norm_real, norm_real, Real.norm_of_nonneg hP0,
            Real.norm_of_nonneg (sub_nonneg.mpr hP1)]
          ring
  -- the real part of the power of the unperturbed point
  have hre := chord_marginPhase_pow_re k hk P
  rw [← hz] at hre
  obtain ⟨hR0, hR1⟩ := chordRadial_bounds ht0 ht1 hkt hP0 hP1
  -- reduction to modulus one and scale one
  have hω1 : ‖ω‖ = 1 := norm_eq_one_of_pow_eq_one hω (by positivity)
  have hω0 : ω ≠ 0 := by
    rintro rfl
    simp at hω1
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨v, hv⟩ : ∃ v : ℂ, v = u / (ω * r) := ⟨_, rfl⟩
  have hu' : u = ω * r * v := by rw [hv]; field_simp
  have hvz : ‖v - z‖ ≤ 1 / (40 * k) := by
    have h : u - ω * r * z = ω * r * (v - z) := by rw [hu']; ring
    rw [h, norm_mul, norm_mul, hω1, one_mul, norm_real, Real.norm_of_nonneg hr.le] at hu
    rw [← mul_le_mul_iff_right₀ hr]
    calc r * ‖v - z‖ ≤ r / (40 * k) := hu
      _ = r * (1 / (40 * k)) := by ring
  have hupow : (u ^ (4 * k)).re = r ^ (4 * k) * (v ^ (4 * k)).re := by
    rw [hu', mul_pow, mul_pow, hω, one_mul, ← ofReal_pow, re_ofReal_mul]
  have hrpow : 0 < r ^ (4 * k) := by positivity
  have hpert : |(v ^ (4 * k)).re - (z ^ (4 * k)).re| ≤ 1 / 9 := by
    rw [← sub_re]
    exact (abs_re_le_norm _).trans (norm_pow_sub_pow_le_one_ninth hk hz1 hvz)
  rw [abs_le] at hpert
  refine ⟨fun hP => ?_, fun hP => ?_⟩
  · have hcos := cos_chordAngle_le ht0 ht1 hkt hP hP1
    rw [hupow]
    apply mul_neg_of_pos_of_neg hrpow
    nlinarith
  · have hcos := le_cos_chordAngle ht0 hkt hP0 hP
    rw [hupow]
    apply mul_pos hrpow
    nlinarith

end JonesApproximation
