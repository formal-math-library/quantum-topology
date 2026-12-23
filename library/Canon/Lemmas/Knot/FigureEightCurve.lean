/-
The standard parametrized figure-eight curve in Euclidean 3-space, with its regularity and
injectivity.
-/
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The figure-eight curve in `ℝ³`

This file holds the explicit `2π`-periodic curve

`t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)`

from which the figure-eight knot is built, and proves the four facts that make it a parametrized
knot: smoothness, periodicity, nowhere vanishing velocity, and injectivity modulo the period.

It also describes the projection of the curve to the horizontal plane: the projection has exactly
four double points, `(± 3 / 2, 0)` and `(0, ± 5 / 2)`, the two branches at each of them have the
opposite heights `± √3 / 2`, and along the curve the branches pass alternately over and under
(`Knot.figureEightCurve_planar_eq_iff`, `Knot.figureEightCurve_doublePoint` and the values at the
eight parameters `± π / 6`, `± π / 3`, `± 2π / 3`, `± 5π / 6`). Finally the family
`Knot.figureEightTurn` of the curves turned about the first axis joins the curve to itself run
backwards.
-/

open scoped ContDiff

noncomputable section

namespace Knot

/-- The figure-eight curve `t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)`: it winds three
times around the vertical axis while its distance to the axis and its height oscillate. -/
def figureEightCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + Real.cos (2 * t)) * Real.cos (3 * t), (2 + Real.cos (2 * t)) * Real.sin (3 * t),
    Real.sin (4 * t)]

/-- The figure-eight curve is smooth. -/
theorem contDiff_figureEightCurve : ContDiff ℝ ∞ figureEightCurve := by
  rw [contDiff_euclidean]
  have c2 : ContDiff ℝ ∞ (fun t : ℝ => Real.cos (2 * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have c3 : ContDiff ℝ ∞ (fun t : ℝ => Real.cos (3 * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have s3 : ContDiff ℝ ∞ (fun t : ℝ => Real.sin (3 * t)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have s4 : ContDiff ℝ ∞ (fun t : ℝ => Real.sin (4 * t)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  intro i
  fin_cases i
  · exact (contDiff_const.add c2).mul c3
  · exact (contDiff_const.add c2).mul s3
  · exact s4

/-- The figure-eight curve has period `2π`. -/
theorem periodic_figureEightCurve : Function.Periodic figureEightCurve (2 * Real.pi) := by
  intro t
  have h2 : 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
  have h3 : 3 * (t + 2 * Real.pi) = 3 * t + (3 : ℕ) * (2 * Real.pi) := by push_cast; ring
  have h4 : 4 * (t + 2 * Real.pi) = 4 * t + (4 : ℕ) * (2 * Real.pi) := by push_cast; ring
  simp only [figureEightCurve, h2, h3, h4, Real.cos_add_nat_mul_two_pi,
    Real.sin_add_nat_mul_two_pi]

/-- The velocity of the figure-eight curve. -/
theorem hasDerivAt_figureEightCurve (t : ℝ) : HasDerivAt figureEightCurve
    (!₂[-(2 * Real.sin (2 * t)) * Real.cos (3 * t)
        + (2 + Real.cos (2 * t)) * (-(3 * Real.sin (3 * t))),
      -(2 * Real.sin (2 * t)) * Real.sin (3 * t)
        + (2 + Real.cos (2 * t)) * (3 * Real.cos (3 * t)),
      4 * Real.cos (4 * t)] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact ((hasDerivAt_cos_mul 2 t).const_add 2).mul (hasDerivAt_cos_mul 3 t)
  · exact ((hasDerivAt_cos_mul 2 t).const_add 2).mul (hasDerivAt_sin_mul 3 t)
  · exact hasDerivAt_sin_mul 4 t

/-- The squared length of the horizontal part of the velocity of the figure-eight curve is
`4 sin² 2t + 9 (2 + cos 2t)²`. -/
theorem figureEightCurve_planar_speed_sq (t : ℝ) :
    (-(2 * Real.sin (2 * t)) * Real.cos (3 * t)
        + (2 + Real.cos (2 * t)) * (-(3 * Real.sin (3 * t)))) ^ 2
      + (-(2 * Real.sin (2 * t)) * Real.sin (3 * t)
        + (2 + Real.cos (2 * t)) * (3 * Real.cos (3 * t))) ^ 2
      = 4 * Real.sin (2 * t) ^ 2 + 9 * (2 + Real.cos (2 * t)) ^ 2 := by
  have hcs := Real.sin_sq_add_cos_sq (3 * t)
  linear_combination (4 * Real.sin (2 * t) ^ 2 + 9 * (2 + Real.cos (2 * t)) ^ 2) * hcs

/-- The velocity of the figure-eight curve vanishes nowhere: already its horizontal part has
squared length `4 sin² 2t + 9 (2 + cos 2t)² ≥ 9`. -/
theorem deriv_figureEightCurve_ne_zero (t : ℝ) : deriv figureEightCurve t ≠ 0 := by
  rw [(hasDerivAt_figureEightCurve t).deriv]
  intro h
  have h0 : -(2 * Real.sin (2 * t)) * Real.cos (3 * t)
      + (2 + Real.cos (2 * t)) * (-(3 * Real.sin (3 * t))) = 0 :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h1 : -(2 * Real.sin (2 * t)) * Real.sin (3 * t)
      + (2 + Real.cos (2 * t)) * (3 * Real.cos (3 * t)) = 0 :=
    congrFun (congrArg WithLp.ofLp h) 1
  have key := figureEightCurve_planar_speed_sq t
  rw [h0, h1] at key
  have hpos : 0 < 2 + Real.cos (2 * t) := by linarith [Real.neg_one_le_cos (2 * t)]
  nlinarith [sq_nonneg (Real.sin (2 * t)), sq_pos_of_pos hpos]

/-- Two parameters at which the figure-eight curve has the same horizontal projection have the
same distance to the axis and the same direction: `cos 2s = cos 2t`, `cos 3s = cos 3t` and
`sin 3s = sin 3t`. -/
theorem figureEightCurve_planar_eq {s t : ℝ}
    (h0 : figureEightCurve s 0 = figureEightCurve t 0)
    (h1 : figureEightCurve s 1 = figureEightCurve t 1) :
    Real.cos (2 * s) = Real.cos (2 * t) ∧ Real.cos (3 * s) = Real.cos (3 * t) ∧
      Real.sin (3 * s) = Real.sin (3 * t) := by
  have h0 : (2 + Real.cos (2 * s)) * Real.cos (3 * s)
      = (2 + Real.cos (2 * t)) * Real.cos (3 * t) := h0
  have h1 : (2 + Real.cos (2 * s)) * Real.sin (3 * s)
      = (2 + Real.cos (2 * t)) * Real.sin (3 * t) := h1
  have hps : 0 < 2 + Real.cos (2 * s) := by linarith [Real.neg_one_le_cos (2 * s)]
  have hpt : 0 < 2 + Real.cos (2 * t) := by linarith [Real.neg_one_le_cos (2 * t)]
  have hsq : (2 + Real.cos (2 * s)) ^ 2 = (2 + Real.cos (2 * t)) ^ 2 := by
    have e1 : (2 + Real.cos (2 * s)) ^ 2 = ((2 + Real.cos (2 * s)) * Real.cos (3 * s)) ^ 2
        + ((2 + Real.cos (2 * s)) * Real.sin (3 * s)) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (3 * s); nlinarith
    have e2 : (2 + Real.cos (2 * t)) ^ 2 = ((2 + Real.cos (2 * t)) * Real.cos (3 * t)) ^ 2
        + ((2 + Real.cos (2 * t)) * Real.sin (3 * t)) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (3 * t); nlinarith
    rw [e1, e2, h0, h1]
  have hr : 2 + Real.cos (2 * s) = 2 + Real.cos (2 * t) := by nlinarith
  rw [hr] at h0 h1
  exact ⟨by linarith, mul_left_cancel₀ hpt.ne' h0, mul_left_cancel₀ hpt.ne' h1⟩

/-- The figure-eight curve is injective modulo its period: equal distance to the axis gives
`s ≡ ± t` modulo `π`, equal direction gives `3 s ≡ 3 t` modulo `2π`, and in the case `s ≡ - t`
equal heights force `sin 4t = 0`, which together give `s ≡ t` modulo `2π`. -/
theorem figureEightCurve_injective {s t : ℝ} (h : figureEightCurve s = figureEightCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h2 : Real.sin (4 * s) = Real.sin (4 * t) := congrFun (congrArg WithLp.ofLp h) 2
  obtain ⟨hc2, hc3, hs3⟩ := figureEightCurve_planar_eq (congrFun (congrArg WithLp.ofLp h) 0)
    (congrFun (congrArg WithLp.ofLp h) 1)
  obtain ⟨a, ha⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq hc3 hs3
  obtain ⟨b, hb | hb⟩ := Real.cos_eq_cos_iff.mp hc2
  · -- `2 t = 2 b π + 2 s`
    refine ⟨a + b, ?_⟩
    push_cast
    linarith
  · -- `2 t = 2 b π - 2 s`, so `4 s = 4 b π - 4 t` and `sin 4t = 0`
    have h4 : 4 * s = -(4 * t) + (2 * b : ℤ) * (2 * Real.pi) := by push_cast; linarith
    rw [h4, Real.sin_add_int_mul_two_pi, Real.sin_neg] at h2
    have hz : Real.sin (4 * t) = 0 := by linarith
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hz
    refine ⟨2 * b - m - a, ?_⟩
    push_cast
    linarith

/-! ### Coordinates and values -/

theorem figureEightCurve_apply_zero (t : ℝ) :
    figureEightCurve t 0 = (2 + Real.cos (2 * t)) * Real.cos (3 * t) := rfl

theorem figureEightCurve_apply_one (t : ℝ) :
    figureEightCurve t 1 = (2 + Real.cos (2 * t)) * Real.sin (3 * t) := rfl

theorem figureEightCurve_apply_two (t : ℝ) :
    figureEightCurve t 2 = Real.sin (4 * t) := rfl

/-- A point of `ℝ³` with given coordinates. -/
theorem eq_vec_of_apply {p : EuclideanSpace ℝ (Fin 3)} {a b c : ℝ} (h0 : p 0 = a) (h1 : p 1 = b)
    (h2 : p 2 = c) : p = !₂[a, b, c] := by
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-- The figure-eight curve at a parameter with cosine `x` and sine `y`, as polynomials in `x` and
`y`. -/
theorem figureEightCurve_of_cos_sin {t x y : ℝ} (hx : Real.cos t = x) (hy : Real.sin t = y) :
    figureEightCurve t = !₂[(1 + 2 * x ^ 2) * (4 * x ^ 3 - 3 * x),
      (1 + 2 * x ^ 2) * (3 * y - 4 * y ^ 3), 4 * y * x * (2 * x ^ 2 - 1)] := by
  have h4 : 4 * t = 2 * (2 * t) := by ring
  subst hx hy
  refine eq_vec_of_apply ?_ ?_ ?_
  · rw [figureEightCurve_apply_zero, Real.cos_two_mul, Real.cos_three_mul]
    ring
  · rw [figureEightCurve_apply_one, Real.cos_two_mul, Real.sin_three_mul]
    ring
  · rw [figureEightCurve_apply_two, h4, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]
    ring

/-- The figure-eight curve at a parameter with `cos² = 3 / 4` and `sin² = 1 / 4`. -/
theorem figureEightCurve_of_cos_sq_eq_three_quarters {t x y : ℝ} (hx : Real.cos t = x)
    (hy : Real.sin t = y) (hx2 : x ^ 2 = 3 / 4) (hy2 : y ^ 2 = 1 / 4) :
    figureEightCurve t = !₂[0, 5 * y, 2 * x * y] := by
  rw [figureEightCurve_of_cos_sin hx hy]
  refine eq_vec_of_apply ?_ ?_ ?_
  · simp only [Matrix.cons_val_zero]
    linear_combination (4 * x * (1 + 2 * x ^ 2)) * hx2
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination (2 * (3 * y - 4 * y ^ 3)) * hx2 + (-10 * y) * hy2
  · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linear_combination (8 * x * y) * hx2

/-- The figure-eight curve at a parameter with `cos² = 1 / 4` and `sin² = 3 / 4`. -/
theorem figureEightCurve_of_cos_sq_eq_one_quarter {t x y : ℝ} (hx : Real.cos t = x)
    (hy : Real.sin t = y) (hx2 : x ^ 2 = 1 / 4) (hy2 : y ^ 2 = 3 / 4) :
    figureEightCurve t = !₂[-(3 * x), 0, -(2 * x * y)] := by
  rw [figureEightCurve_of_cos_sin hx hy]
  refine eq_vec_of_apply ?_ ?_ ?_
  · simp only [Matrix.cons_val_zero]
    linear_combination (8 * x ^ 3) * hx2
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination (-4 * y * (1 + 2 * x ^ 2)) * hy2
  · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linear_combination (8 * x * y) * hx2

theorem sqrt_three_div_two_sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem neg_sqrt_three_div_two_sq : (-(Real.sqrt 3 / 2)) ^ 2 = 3 / 4 := by
  rw [neg_sq, sqrt_three_div_two_sq]

theorem cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

theorem sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

theorem cos_five_pi_div_six : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
  have h : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_six]

theorem sin_five_pi_div_six : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
  have h : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_six]

/-- The figure-eight curve starts at the point `(3, 0, 0)`. -/
theorem figureEightCurve_zero : figureEightCurve 0 = !₂[3, 0, 0] := by
  rw [figureEightCurve_of_cos_sin Real.cos_zero Real.sin_zero]
  norm_num

/-- After a quarter of the period the figure-eight curve is at the point `(0, -1, 0)`. -/
theorem figureEightCurve_pi_div_two : figureEightCurve (Real.pi / 2) = !₂[0, -1, 0] := by
  rw [figureEightCurve_of_cos_sin Real.cos_pi_div_two Real.sin_pi_div_two]
  norm_num

theorem figureEightCurve_pi_div_six :
    figureEightCurve (Real.pi / 6) = !₂[0, 5 / 2, Real.sqrt 3 / 2] := by
  rw [figureEightCurve_of_cos_sq_eq_three_quarters Real.cos_pi_div_six Real.sin_pi_div_six
    sqrt_three_div_two_sq (by norm_num)]
  congr 1
  ext i
  fin_cases i <;> simp <;> ring

theorem figureEightCurve_five_pi_div_six :
    figureEightCurve (5 * Real.pi / 6) = !₂[0, 5 / 2, -(Real.sqrt 3 / 2)] := by
  rw [figureEightCurve_of_cos_sq_eq_three_quarters cos_five_pi_div_six sin_five_pi_div_six
    neg_sqrt_three_div_two_sq (by norm_num)]
  congr 1
  ext i
  fin_cases i <;> simp <;> ring

theorem figureEightCurve_neg_pi_div_six :
    figureEightCurve (-(Real.pi / 6)) = !₂[0, -(5 / 2), -(Real.sqrt 3 / 2)] := by
  rw [figureEightCurve_of_cos_sq_eq_three_quarters
    ((Real.cos_neg _).trans Real.cos_pi_div_six)
    ((Real.sin_neg _).trans (congrArg Neg.neg Real.sin_pi_div_six))
    sqrt_three_div_two_sq (by norm_num)]
  congr 1
  ext i
  fin_cases i <;> simp <;> ring

theorem figureEightCurve_neg_five_pi_div_six :
    figureEightCurve (-(5 * Real.pi / 6)) = !₂[0, -(5 / 2), Real.sqrt 3 / 2] := by
  rw [figureEightCurve_of_cos_sq_eq_three_quarters
    ((Real.cos_neg _).trans cos_five_pi_div_six)
    ((Real.sin_neg _).trans (congrArg Neg.neg sin_five_pi_div_six))
    neg_sqrt_three_div_two_sq (by norm_num)]
  congr 1
  ext i
  fin_cases i <;> simp <;> ring

theorem figureEightCurve_pi_div_three :
    figureEightCurve (Real.pi / 3) = !₂[-(3 / 2), 0, -(Real.sqrt 3 / 2)] := by
  rw [figureEightCurve_of_cos_sq_eq_one_quarter Real.cos_pi_div_three Real.sin_pi_div_three
    (by norm_num) sqrt_three_div_two_sq]
  congr 1
  ext i
  fin_cases i <;> simp
  ring

theorem figureEightCurve_two_pi_div_three :
    figureEightCurve (2 * Real.pi / 3) = !₂[3 / 2, 0, Real.sqrt 3 / 2] := by
  rw [figureEightCurve_of_cos_sq_eq_one_quarter cos_two_pi_div_three sin_two_pi_div_three
    (by norm_num) sqrt_three_div_two_sq]
  congr 1
  ext i
  fin_cases i <;> simp
  ring

theorem figureEightCurve_neg_pi_div_three :
    figureEightCurve (-(Real.pi / 3)) = !₂[-(3 / 2), 0, Real.sqrt 3 / 2] := by
  rw [figureEightCurve_of_cos_sq_eq_one_quarter
    ((Real.cos_neg _).trans Real.cos_pi_div_three)
    ((Real.sin_neg _).trans (congrArg Neg.neg Real.sin_pi_div_three))
    (by norm_num) neg_sqrt_three_div_two_sq]
  congr 1
  ext i
  fin_cases i <;> simp
  ring

theorem figureEightCurve_neg_two_pi_div_three :
    figureEightCurve (-(2 * Real.pi / 3)) = !₂[3 / 2, 0, -(Real.sqrt 3 / 2)] := by
  rw [figureEightCurve_of_cos_sq_eq_one_quarter
    ((Real.cos_neg _).trans cos_two_pi_div_three)
    ((Real.sin_neg _).trans (congrArg Neg.neg sin_two_pi_div_three))
    (by norm_num) neg_sqrt_three_div_two_sq]
  congr 1
  ext i
  fin_cases i <;> simp
  ring

/-! ### The double points of the horizontal projection -/

/-- Two parameters of the figure-eight curve have the same horizontal projection exactly when they
differ by a multiple of the period, or their sum is a multiple of `π` and their difference is a
multiple of `2π / 3`. -/
theorem figureEightCurve_planar_eq_iff {s t : ℝ} :
    (figureEightCurve s 0 = figureEightCurve t 0 ∧ figureEightCurve s 1 = figureEightCurve t 1) ↔
      (∃ k : ℤ, s - t = k * (2 * Real.pi)) ∨
        ∃ a b : ℤ, s + t = b * Real.pi ∧ 3 * (s - t) = a * (2 * Real.pi) := by
  constructor
  · rintro ⟨h0, h1⟩
    obtain ⟨hc2, hc3, hs3⟩ := figureEightCurve_planar_eq h0 h1
    obtain ⟨a, ha⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq hc3 hs3
    obtain ⟨b, hb | hb⟩ := Real.cos_eq_cos_iff.mp hc2
    · left
      refine ⟨a + b, ?_⟩
      push_cast
      linarith
    · right
      exact ⟨a, b, by linarith, by linarith⟩
  · rintro (⟨k, hk⟩ | ⟨a, b, hb, ha⟩)
    · have hs : s = t + k * (2 * Real.pi) := by linarith
      rw [hs, periodic_figureEightCurve.int_mul k t]
      exact ⟨rfl, rfl⟩
    · have h2 : 2 * s = -(2 * t) + b * (2 * Real.pi) := by linarith
      have h3 : 3 * s = 3 * t + a * (2 * Real.pi) := by linarith
      constructor <;>
        simp only [figureEightCurve_apply_zero, figureEightCurve_apply_one, h2, h3,
          Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_neg]

/-- At a double point of the horizontal projection of the figure-eight curve, the sum of the two
parameters is a multiple of `π`. -/
theorem figureEightCurve_doublePoint_add {s t : ℝ} (hne : ∀ k : ℤ, s - t ≠ k * (2 * Real.pi))
    (h0 : figureEightCurve s 0 = figureEightCurve t 0)
    (h1 : figureEightCurve s 1 = figureEightCurve t 1) : ∃ b : ℤ, s + t = b * Real.pi := by
  rcases figureEightCurve_planar_eq_iff.mp ⟨h0, h1⟩ with ⟨k, hk⟩ | ⟨a, b, hb, -⟩
  · exact absurd hk (hne k)
  · exact ⟨b, hb⟩

/-- At a double point of the horizontal projection of the figure-eight curve, either
`sin² s = 3 / 4` or `cos² s = 3 / 4`. -/
theorem figureEightCurve_doublePoint_sq {s t : ℝ} (hne : ∀ k : ℤ, s - t ≠ k * (2 * Real.pi))
    (h0 : figureEightCurve s 0 = figureEightCurve t 0)
    (h1 : figureEightCurve s 1 = figureEightCurve t 1) :
    Real.sin s ^ 2 = 3 / 4 ∨ Real.cos s ^ 2 = 3 / 4 := by
  obtain ⟨-, hc3, hs3⟩ := figureEightCurve_planar_eq h0 h1
  obtain ⟨b, hb⟩ := figureEightCurve_doublePoint_add hne h0 h1
  rcases Int.even_or_odd' b with ⟨c, rfl | rfl⟩
  · -- `s + t = 2 c π`: then `sin 3t = - sin 3s`, so `sin 3s = 0`, while `sin s ≠ 0`
    left
    have h3 : 3 * t = -(3 * s) + (3 * c : ℤ) * (2 * Real.pi) := by push_cast at hb ⊢; linarith
    rw [h3, Real.sin_add_int_mul_two_pi, Real.sin_neg] at hs3
    have hz : Real.sin (3 * s) = 0 := by linarith
    have hy : Real.sin s ≠ 0 := by
      intro h
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h
      apply hne (m - c)
      push_cast at hb ⊢
      linarith
    rw [Real.sin_three_mul] at hz
    have : Real.sin s * (3 - 4 * Real.sin s ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hy
    · linarith
  · -- `s + t = (2 c + 1) π`: then `cos 3t = - cos 3s`, so `cos 3s = 0`, while `cos s ≠ 0`
    right
    have h3 : 3 * t = (Real.pi - 3 * s) + (3 * c + 1 : ℤ) * (2 * Real.pi) := by
      push_cast at hb ⊢; linarith
    rw [h3, Real.cos_add_int_mul_two_pi, Real.cos_pi_sub] at hc3
    have hz : Real.cos (3 * s) = 0 := by linarith
    have hx : Real.cos s ≠ 0 := by
      intro h
      obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.mp h
      apply hne (m - c)
      push_cast at hb ⊢
      linarith
    rw [Real.cos_three_mul] at hz
    have : Real.cos s * (4 * Real.cos s ^ 2 - 3) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hx
    · linarith

/-- The double points of the horizontal projection of the figure-eight curve: if two parameters
that do not differ by a multiple of the period have the same horizontal projection, then this
projection is one of the four points `(± 3 / 2, 0)`, `(0, ± 5 / 2)`, the height of each of the two
branches is `√3 / 2` in absolute value, and the two heights are opposite. -/
theorem figureEightCurve_doublePoint {s t : ℝ} (hne : ∀ k : ℤ, s - t ≠ k * (2 * Real.pi))
    (h0 : figureEightCurve s 0 = figureEightCurve t 0)
    (h1 : figureEightCurve s 1 = figureEightCurve t 1) :
    ((figureEightCurve s 0 = -(3 / 2) ∨ figureEightCurve s 0 = 3 / 2) ∧ figureEightCurve s 1 = 0 ∨
        figureEightCurve s 0 = 0 ∧
          (figureEightCurve s 1 = 5 / 2 ∨ figureEightCurve s 1 = -(5 / 2))) ∧
      figureEightCurve s 2 ^ 2 = 3 / 4 ∧ figureEightCurve t 2 = -figureEightCurve s 2 := by
  have hxy := Real.sin_sq_add_cos_sq s
  refine ⟨?_, ?_, ?_⟩
  · rcases figureEightCurve_doublePoint_sq hne h0 h1 with h | h
    · left
      have hx2 : Real.cos s ^ 2 = 1 / 4 := by linarith
      rw [figureEightCurve_of_cos_sq_eq_one_quarter rfl rfl hx2 h]
      have hx : Real.cos s = 1 / 2 ∨ Real.cos s = -(1 / 2) := by
        have : (Real.cos s - 1 / 2) * (Real.cos s + 1 / 2) = 0 := by linarith
        rcases mul_eq_zero.mp this with h' | h'
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      refine ⟨?_, by simp⟩
      rcases hx with hx | hx
      · left
        simp [hx]
        norm_num
      · right
        simp [hx]
        norm_num
    · right
      have hy2 : Real.sin s ^ 2 = 1 / 4 := by linarith
      rw [figureEightCurve_of_cos_sq_eq_three_quarters rfl rfl h hy2]
      have hy : Real.sin s = 1 / 2 ∨ Real.sin s = -(1 / 2) := by
        have : (Real.sin s - 1 / 2) * (Real.sin s + 1 / 2) = 0 := by linarith
        rcases mul_eq_zero.mp this with h' | h'
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      refine ⟨by simp, ?_⟩
      rcases hy with hy | hy
      · left
        simp [hy]
        norm_num
      · right
        simp [hy]
        norm_num
  · rcases figureEightCurve_doublePoint_sq hne h0 h1 with h | h
    · have hx2 : Real.cos s ^ 2 = 1 / 4 := by linarith
      rw [figureEightCurve_of_cos_sq_eq_one_quarter rfl rfl hx2 h]
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      linear_combination (4 * Real.sin s ^ 2) * hx2 + h
    · have hy2 : Real.sin s ^ 2 = 1 / 4 := by linarith
      rw [figureEightCurve_of_cos_sq_eq_three_quarters rfl rfl h hy2]
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      linear_combination (4 * Real.sin s ^ 2) * h + 3 * hy2
  · obtain ⟨b, hb⟩ := figureEightCurve_doublePoint_add hne h0 h1
    have h4 : 4 * t = -(4 * s) + (2 * b : ℤ) * (2 * Real.pi) := by push_cast; linarith
    rw [figureEightCurve_apply_two, figureEightCurve_apply_two, h4,
      Real.sin_add_int_mul_two_pi, Real.sin_neg]

/-! ### The half turn about the first axis reverses the curve -/

/-- The figure-eight curve turned by the angle `π u` about the first coordinate axis. -/
def figureEightTurn (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[figureEightCurve t 0,
    Real.cos (Real.pi * u) * figureEightCurve t 1 - Real.sin (Real.pi * u) * figureEightCurve t 2,
    Real.sin (Real.pi * u) * figureEightCurve t 1 + Real.cos (Real.pi * u) * figureEightCurve t 2]

/-- Turned by the angle `0`, the figure-eight curve is itself. -/
theorem figureEightTurn_zero (t : ℝ) : figureEightTurn 0 t = figureEightCurve t := by
  symm
  refine eq_vec_of_apply rfl ?_ ?_ <;> simp

/-- Turned by the angle `π`, the figure-eight curve is itself run backwards. -/
theorem figureEightTurn_one (t : ℝ) : figureEightTurn 1 t = figureEightCurve (-t) := by
  symm
  refine eq_vec_of_apply ?_ ?_ ?_
  · simp [figureEightCurve_apply_zero, mul_neg]
  · simp [figureEightCurve_apply_one, figureEightCurve_apply_two, mul_neg]
  · simp [figureEightCurve_apply_one, figureEightCurve_apply_two, mul_neg]

/-- The turned figure-eight curves depend smoothly on the angle and on the parameter jointly. -/
theorem contDiff_figureEightTurn_uncurry :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => figureEightTurn p.1 p.2 := by
  rw [contDiff_euclidean]
  have hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => figureEightCurve p.2 i := fun i =>
    (contDiff_euclidean.mp contDiff_figureEightCurve i).comp contDiff_snd
  have hcos : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos (Real.pi * p.1) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
  have hsin : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin (Real.pi * p.1) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
  intro i
  fin_cases i
  · exact hc 0
  · exact (hcos.mul (hc 1)).sub (hsin.mul (hc 2))
  · exact (hsin.mul (hc 1)).add (hcos.mul (hc 2))

/-- Each turned figure-eight curve has period `2π`. -/
theorem periodic_figureEightTurn (u : ℝ) :
    Function.Periodic (figureEightTurn u) (2 * Real.pi) := by
  intro t
  simp only [figureEightTurn, periodic_figureEightCurve t]

/-- Each turned figure-eight curve is injective modulo its period. -/
theorem figureEightTurn_injective (u : ℝ) {s t : ℝ}
    (h : figureEightTurn u s = figureEightTurn u t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : figureEightCurve s 0 = figureEightCurve t 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.cos (Real.pi * u) * figureEightCurve s 1
      - Real.sin (Real.pi * u) * figureEightCurve s 2
      = Real.cos (Real.pi * u) * figureEightCurve t 1
        - Real.sin (Real.pi * u) * figureEightCurve t 2 := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : Real.sin (Real.pi * u) * figureEightCurve s 1
      + Real.cos (Real.pi * u) * figureEightCurve s 2
      = Real.sin (Real.pi * u) * figureEightCurve t 1
        + Real.cos (Real.pi * u) * figureEightCurve t 2 := congrFun (congrArg WithLp.ofLp h) 2
  have hcs := Real.sin_sq_add_cos_sq (Real.pi * u)
  have e1 : figureEightCurve s 1 = figureEightCurve t 1 := by
    linear_combination Real.cos (Real.pi * u) * h1 + Real.sin (Real.pi * u) * h2
      - (figureEightCurve s 1 - figureEightCurve t 1) * hcs
  have e2 : figureEightCurve s 2 = figureEightCurve t 2 := by
    linear_combination Real.cos (Real.pi * u) * h2 - Real.sin (Real.pi * u) * h1
      - (figureEightCurve s 2 - figureEightCurve t 2) * hcs
  apply figureEightCurve_injective
  ext i
  fin_cases i
  · exact h0
  · exact e1
  · exact e2

/-- The velocity of a turned figure-eight curve vanishes nowhere. -/
theorem deriv_figureEightTurn_ne_zero (u t : ℝ) : deriv (figureEightTurn u) t ≠ 0 := by
  have hd := hasDerivAt_euclidean_iff.mp (hasDerivAt_figureEightCurve t)
  set v : EuclideanSpace ℝ (Fin 3) := !₂[-(2 * Real.sin (2 * t)) * Real.cos (3 * t)
        + (2 + Real.cos (2 * t)) * (-(3 * Real.sin (3 * t))),
      -(2 * Real.sin (2 * t)) * Real.sin (3 * t)
        + (2 + Real.cos (2 * t)) * (3 * Real.cos (3 * t)),
      4 * Real.cos (4 * t)] with hv
  have hturn : HasDerivAt (figureEightTurn u)
      (!₂[v 0, Real.cos (Real.pi * u) * v 1 - Real.sin (Real.pi * u) * v 2,
        Real.sin (Real.pi * u) * v 1 + Real.cos (Real.pi * u) * v 2] : EuclideanSpace ℝ (Fin 3))
      t := by
    rw [hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · exact hd 0
    · exact ((hd 1).const_mul _).sub ((hd 2).const_mul _)
    · exact ((hd 1).const_mul _).add ((hd 2).const_mul _)
  rw [hturn.deriv]
  intro h
  have h0 : v 0 = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.cos (Real.pi * u) * v 1 - Real.sin (Real.pi * u) * v 2 = 0 :=
    congrFun (congrArg WithLp.ofLp h) 1
  have h2 : Real.sin (Real.pi * u) * v 1 + Real.cos (Real.pi * u) * v 2 = 0 :=
    congrFun (congrArg WithLp.ofLp h) 2
  have hcs := Real.sin_sq_add_cos_sq (Real.pi * u)
  have e1 : v 1 = 0 := by
    linear_combination Real.cos (Real.pi * u) * h1 + Real.sin (Real.pi * u) * h2 - v 1 * hcs
  have e2 : v 2 = 0 := by
    linear_combination Real.cos (Real.pi * u) * h2 - Real.sin (Real.pi * u) * h1 - v 2 * hcs
  apply deriv_figureEightCurve_ne_zero t
  rw [(hasDerivAt_figureEightCurve t).deriv]
  ext i
  fin_cases i
  · exact h0
  · exact e1
  · exact e2

end Knot
