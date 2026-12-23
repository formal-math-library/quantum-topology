/-
Real combinations of two complex numbers, and the logarithms of the holonomies of some explicit
shape parameters of the figure-eight knot complement.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Shape parameters of the figure-eight knot complement

The complement of the figure-eight knot is glued from two ideal tetrahedra with shape parameters
`z` and `w`, and the holonomies of the meridian and of the longitude are `w (1 - z)` and
`(z (1 - z))²`. This file collects

* the solution of `p u + q v = x` in real numbers `p`, `q`, for complex numbers `u`, `v` that are
  linearly independent over the real numbers (`linearIndependent_pair_iff_det_ne_zero`,
  `real_combination_eq_iff`);
* the holonomies of the shapes `((1 + (2 - √3) i) / 2, (1 + (2 + √3) i) / 2)` (`six`), of the
  shapes `((-1 + √7 i) / 4, (5 + √7 i) / 4)` (`arccos`), of the complete structure
  `((1 + √3 i) / 2, (1 + √3 i) / 2)` (`complete`) and of the solution
  `((1 - √3 i) / 2, (1 + √3 i) / 2)` of the gluing equation (`conj`);
* the holonomies of the solutions of the gluing equation got from `six` by moving the first
  shape (`lowerLeft`), the second (`lowerRight`) or both (`lower`) to the lower half plane, and
  of the shapes `((-1 + √7 i) / 4, (5 + √7 i) / 2)` in the upper half plane, which do not satisfy
  the gluing equation (`double`);
* for shapes in the upper half plane that satisfy the gluing equation, the two logarithms are
  linearly independent over the real numbers as soon as a real combination of them is `2 π i`
  (`linearIndependent_of_combination_eq`).
-/

open Complex

namespace Hyperbolic.FigureEightShapes

/-- Two complex numbers are linearly independent over the real numbers exactly when
`re u * im v - im u * re v` is not zero. -/
theorem linearIndependent_pair_iff_det_ne_zero (u v : ℂ) :
    LinearIndependent ℝ ![u, v] ↔ u.re * v.im - u.im * v.re ≠ 0 := by
  rw [LinearIndependent.pair_iff]
  constructor
  · intro h hD
    by_cases hv : v = 0
    · have := h 0 1 (by simp [hv])
      exact one_ne_zero this.2
    · by_cases hvr : v.re = 0
      · have hvi : v.im ≠ 0 := fun hvi => hv (Complex.ext hvr hvi)
        have hur : u.re = 0 := by
          have : u.re * v.im = 0 := by rw [hvr] at hD; linarith
          rcases mul_eq_zero.1 this with h1 | h1
          · exact h1
          · exact absurd h1 hvi
        have := h v.im (-u.im) (by
          apply Complex.ext
          · simp [hur, hvr]
          · simp; ring)
        exact hvi this.1
      · have := h v.re (-u.re) (by
          apply Complex.ext
          · simp; ring
          · simp; linarith)
        exact hvr this.1
  · intro hD s t hst
    have h1 : s * u.re + t * v.re = 0 := by
      have := congrArg Complex.re hst
      simpa using this
    have h2 : s * u.im + t * v.im = 0 := by
      have := congrArg Complex.im hst
      simpa using this
    have hs : s * (u.re * v.im - u.im * v.re) = 0 := by linear_combination v.im * h1 - v.re * h2
    have ht : t * (u.re * v.im - u.im * v.re) = 0 := by linear_combination u.re * h2 - u.im * h1
    exact ⟨(mul_eq_zero.1 hs).resolve_right hD, (mul_eq_zero.1 ht).resolve_right hD⟩

/-- The real numbers `p`, `q` with `p u + q v = x`, for complex numbers `u`, `v` with
`re u * im v - im u * re v` not zero. -/
theorem real_combination_eq_iff {u v x : ℂ} (hD : u.re * v.im - u.im * v.re ≠ 0) (p q : ℝ) :
    (p : ℂ) * u + q * v = x ↔
      p = (x.re * v.im - x.im * v.re) / (u.re * v.im - u.im * v.re) ∧
        q = (u.re * x.im - u.im * x.re) / (u.re * v.im - u.im * v.re) := by
  constructor
  · intro h
    have h1 : p * u.re + q * v.re = x.re := by
      have := congrArg Complex.re h
      simpa using this
    have h2 : p * u.im + q * v.im = x.im := by
      have := congrArg Complex.im h
      simpa using this
    constructor
    · rw [eq_div_iff hD]
      linear_combination v.im * h1 - v.re * h2
    · rw [eq_div_iff hD]
      linear_combination u.re * h2 - u.im * h1
  · rintro ⟨hp, hq⟩
    rw [eq_div_iff hD] at hp hq
    apply Complex.ext
    · simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      have : (p * u.re + q * v.re - x.re) * (u.re * v.im - u.im * v.re) = 0 := by
        linear_combination u.re * hp + v.re * hq
      have := (mul_eq_zero.1 this).resolve_right hD
      linarith
    · simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      have : (p * u.im + q * v.im - x.im) * (u.re * v.im - u.im * v.re) = 0 := by
        linear_combination u.im * hp + v.im * hq
      have := (mul_eq_zero.1 this).resolve_right hD
      linarith

/-- The square of `√3` is `3`. -/
theorem sqrt_three_mul_self : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- The square of `√7` is `7`. -/
theorem sqrt_seven_mul_self : (√7 : ℝ) * √7 = 7 := Real.mul_self_sqrt (by norm_num)

/-- The principal logarithm of `cos θ + i sin θ` for a real angle `θ` in `(-π, π]`. -/
theorem log_cos_add_sin_mul_I {θ : ℝ} (h₁ : -Real.pi < θ) (h₂ : θ ≤ Real.pi) :
    log ((Real.cos θ : ℂ) + Real.sin θ * I) = θ * I := by
  have h : ((Real.cos θ : ℂ) + Real.sin θ * I) = exp (θ * I) := by
    rw [exp_mul_I, ofReal_cos, ofReal_sin]
  rw [h, log_exp]
  · simpa using h₁
  · simpa using h₂

/-! ### The shapes `((1 + (2 - √3) i) / 2, (1 + (2 + √3) i) / 2)` -/

/-- The first shape `(1 + (2 - √3) i) / 2` of the `(6, 0)` example lies in the upper half
plane. -/
theorem six_im_left : 0 < ((1 + (2 - √3 : ℝ) * I) / 2).im := by
  simp
  nlinarith [sqrt_three_mul_self, Real.sqrt_nonneg 3]

/-- The second shape `(1 + (2 + √3) i) / 2` of the `(6, 0)` example lies in the upper half
plane. -/
theorem six_im_right : 0 < ((1 + (2 + √3 : ℝ) * I) / 2).im := by
  simp
  nlinarith [sqrt_three_mul_self, Real.sqrt_nonneg 3]

/-- The shapes `((1 + (2 - √3) i) / 2, (1 + (2 + √3) i) / 2)` satisfy the gluing equation
`z w (z - 1) (w - 1) = 1`. -/
theorem six_gluing :
    ((1 + (2 - √3 : ℝ) * I) / 2) * ((1 + (2 + √3 : ℝ) * I) / 2) *
      ((1 + (2 - √3 : ℝ) * I) / 2 - 1) * ((1 + (2 + √3 : ℝ) * I) / 2 - 1) = 1 := by
  apply Complex.ext
  · simp
    nlinarith [sqrt_three_mul_self]
  · simp
    nlinarith [sqrt_three_mul_self]

/-- The holonomy `w (1 - z)` of the meridian is `exp (π i / 3)`. -/
theorem six_meridian :
    log (((1 + (2 + √3 : ℝ) * I) / 2) * (1 - (1 + (2 - √3 : ℝ) * I) / 2)) =
      (Real.pi / 3 : ℝ) * I := by
  rw [← log_cos_add_sin_mul_I (θ := Real.pi / 3) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]), Real.cos_pi_div_three, Real.sin_pi_div_three]
  congr 1
  apply Complex.ext
  · simp
    nlinarith [sqrt_three_mul_self]
  · simp
    ring

/-- The product `z (1 - z)` is the positive real number `2 - √3`. -/
theorem six_longitude :
    log (((1 + (2 - √3 : ℝ) * I) / 2) * (1 - (1 + (2 - √3 : ℝ) * I) / 2)) =
      (Real.log (2 - √3) : ℝ) := by
  have h : ((1 + (2 - √3 : ℝ) * I) / 2) * (1 - (1 + (2 - √3 : ℝ) * I) / 2) =
      ((2 - √3 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
      nlinarith [sqrt_three_mul_self]
    · simp
      ring
  have hpos : (0 : ℝ) ≤ 2 - √3 := by
    nlinarith [sqrt_three_mul_self, Real.sqrt_nonneg 3]
  rw [h, ofReal_log hpos]

/-- The product `z (1 - w)` with the two shapes exchanged is `exp (-π i / 3)`. -/
theorem six_swapped :
    log (((1 + (2 - √3 : ℝ) * I) / 2) * (1 - (1 + (2 + √3 : ℝ) * I) / 2)) =
      (-(Real.pi / 3) : ℝ) * I := by
  rw [← log_cos_add_sin_mul_I (θ := -(Real.pi / 3)) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]), Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  congr 1
  apply Complex.ext
  · simp
    nlinarith [sqrt_three_mul_self]
  · simp
    ring

/-- The real logarithm of `2 - √3` is not zero, since `2 - √3 < 1`. -/
theorem log_two_sub_sqrt_three_ne_zero : Real.log (2 - √3) ≠ 0 := by
  have h1 : (0 : ℝ) < 2 - √3 := by
    nlinarith [sqrt_three_mul_self, Real.sqrt_nonneg 3]
  have h2 : (2 : ℝ) - √3 < 1 := by
    nlinarith [sqrt_three_mul_self, Real.sqrt_nonneg 3]
  exact (Real.log_neg h1 h2).ne

/-! ### The shapes `((-1 + √7 i) / 4, (5 + √7 i) / 4)` -/

/-- The sine of `arccos (1 / 8)` is `3 √7 / 8`. -/
theorem sin_arccos_one_div_eight : Real.sin (Real.arccos (1 / 8)) = 3 * √7 / 8 := by
  rw [Real.sin_arccos]
  rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
  nlinarith [sqrt_seven_mul_self]

/-- The angle `arccos (1 / 8)` is positive. -/
theorem arccos_one_div_eight_pos : 0 < Real.arccos (1 / 8) :=
  Real.arccos_pos.2 (by norm_num)

/-- The first shape `(-1 + √7 i) / 4` of the `(0, π / arccos (1 / 8))` example lies in the upper
half plane. -/
theorem arccos_im_left : 0 < ((-1 + (√7 : ℝ) * I) / 4).im := by
  simp

/-- The second shape `(5 + √7 i) / 4` of the `(0, π / arccos (1 / 8))` example lies in the upper
half plane. -/
theorem arccos_im_right : 0 < ((5 + (√7 : ℝ) * I) / 4).im := by
  simp

/-- The shapes `((-1 + √7 i) / 4, (5 + √7 i) / 4)` satisfy the gluing equation
`z w (z - 1) (w - 1) = 1`. -/
theorem arccos_gluing :
    ((-1 + (√7 : ℝ) * I) / 4) * ((5 + (√7 : ℝ) * I) / 4) *
      ((-1 + (√7 : ℝ) * I) / 4 - 1) * ((5 + (√7 : ℝ) * I) / 4 - 1) = 1 := by
  apply Complex.ext
  · simp
    nlinarith [sqrt_seven_mul_self]
  · simp
    nlinarith [sqrt_seven_mul_self]

/-- The holonomy `w (1 - z)` of the meridian is `2`. -/
theorem arccos_meridian :
    log (((5 + (√7 : ℝ) * I) / 4) * (1 - (-1 + (√7 : ℝ) * I) / 4)) = (Real.log 2 : ℝ) := by
  have h : ((5 + (√7 : ℝ) * I) / 4) * (1 - (-1 + (√7 : ℝ) * I) / 4) = ((2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
      nlinarith [sqrt_seven_mul_self]
    · simp
      ring
  rw [h, ofReal_log (by norm_num)]

/-- The product `z (1 - z)` is `(1 + 3 √7 i) / 8`, of modulus `1` and argument `arccos (1 / 8)`. -/
theorem arccos_longitude :
    log (((-1 + (√7 : ℝ) * I) / 4) * (1 - (-1 + (√7 : ℝ) * I) / 4)) =
      (Real.arccos (1 / 8) : ℝ) * I := by
  rw [← log_cos_add_sin_mul_I (θ := Real.arccos (1 / 8))
    (by linarith [Real.arccos_nonneg (1 / 8), Real.pi_pos]) (Real.arccos_le_pi _),
    Real.cos_arccos (by norm_num) (by norm_num), sin_arccos_one_div_eight]
  congr 1
  apply Complex.ext
  · simp
    nlinarith [sqrt_seven_mul_self]
  · simp
    ring

/-! ### The complete structure `((1 + √3 i) / 2, (1 + √3 i) / 2)` -/

/-- The shapes `z = w = (1 + √3 i) / 2` of the complete structure satisfy the gluing equation
`z w (z - 1) (w - 1) = 1`. -/
theorem complete_gluing :
    ((1 + (√3 : ℝ) * I) / 2) * ((1 + (√3 : ℝ) * I) / 2) *
      ((1 + (√3 : ℝ) * I) / 2 - 1) * ((1 + (√3 : ℝ) * I) / 2 - 1) = 1 := by
  apply Complex.ext
  · simp
    nlinarith [sqrt_three_mul_self]
  · simp
    nlinarith [sqrt_three_mul_self]

/-- For the complete structure `w (1 - z) = z (1 - z) = 1`. -/
theorem complete_mul :
    ((1 + (√3 : ℝ) * I) / 2) * (1 - (1 + (√3 : ℝ) * I) / 2) = 1 := by
  apply Complex.ext
  · simp
    nlinarith [sqrt_three_mul_self]
  · simp
    ring

/-! ### The solution `((1 - √3 i) / 2, (1 + √3 i) / 2)` of the gluing equation -/

/-- The shapes `((1 - √3 i) / 2, (1 + √3 i) / 2)`, the first in the lower half plane, satisfy the
gluing equation `z w (z - 1) (w - 1) = 1`. -/
theorem conj_gluing :
    ((1 - (√3 : ℝ) * I) / 2) * ((1 + (√3 : ℝ) * I) / 2) *
      ((1 - (√3 : ℝ) * I) / 2 - 1) * ((1 + (√3 : ℝ) * I) / 2 - 1) = 1 := by
  apply Complex.ext
  · simp
    nlinarith [sqrt_three_mul_self]
  · simp
    nlinarith [sqrt_three_mul_self]

/-- The holonomy `w (1 - z)` of the meridian is `exp (2 π i / 3)`. -/
theorem conj_meridian :
    log (((1 + (√3 : ℝ) * I) / 2) * (1 - (1 - (√3 : ℝ) * I) / 2)) =
      (2 * Real.pi / 3 : ℝ) * I := by
  have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  have hs : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [← log_cos_add_sin_mul_I (θ := 2 * Real.pi / 3) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]), hc, hs]
  congr 1
  apply Complex.ext
  · simp
    nlinarith [sqrt_three_mul_self]
  · simp
    ring

/-- The product `z (1 - z)` is `1`. -/
theorem conj_longitude :
    ((1 - (√3 : ℝ) * I) / 2) * (1 - (1 - (√3 : ℝ) * I) / 2) = 1 := by
  apply Complex.ext
  · simp
    nlinarith [sqrt_three_mul_self]
  · simp
    ring

/-! ### The solution `six` with shapes moved to the lower half plane -/

/-- The shape `(1 - (2 - √3) i) / 2` lies in the lower half plane. -/
theorem lowerLeft_im_left : ((1 - (2 - √3 : ℝ) * I) / 2).im < 0 := by
  simp
  nlinarith [sqrt_three_mul_self, Real.sqrt_nonneg 3]

/-- The shapes `((1 - (2 - √3) i) / 2, (1 + (2 + √3) i) / 2)`, the first in the lower half plane,
satisfy the gluing equation `z w (z - 1) (w - 1) = 1`. -/
theorem lowerLeft_gluing :
    ((1 - (2 - √3 : ℝ) * I) / 2) * ((1 + (2 + √3 : ℝ) * I) / 2) *
      ((1 - (2 - √3 : ℝ) * I) / 2 - 1) * ((1 + (2 + √3 : ℝ) * I) / 2 - 1) = 1 := by
  apply Complex.ext
  · simp
    nlinarith [sqrt_three_mul_self]
  · simp
    nlinarith [sqrt_three_mul_self]

/-- The holonomy `w (1 - z)` of the meridian is `i = exp (π i / 2)`. -/
theorem lowerLeft_meridian :
    log (((1 + (2 + √3 : ℝ) * I) / 2) * (1 - (1 - (2 - √3 : ℝ) * I) / 2)) =
      (Real.pi / 2 : ℝ) * I := by
  rw [← log_cos_add_sin_mul_I (θ := Real.pi / 2) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]), Real.cos_pi_div_two, Real.sin_pi_div_two]
  congr 1
  apply Complex.ext
  · simp
    nlinarith [sqrt_three_mul_self]
  · simp
    ring

/-- The product `z (1 - z)` is the positive real number `2 - √3`. -/
theorem lowerLeft_longitude :
    log (((1 - (2 - √3 : ℝ) * I) / 2) * (1 - (1 - (2 - √3 : ℝ) * I) / 2)) =
      (Real.log (2 - √3) : ℝ) := by
  have h : ((1 - (2 - √3 : ℝ) * I) / 2) * (1 - (1 - (2 - √3 : ℝ) * I) / 2) =
      ((2 - √3 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
      nlinarith [sqrt_three_mul_self]
    · simp
      ring
  have hpos : (0 : ℝ) ≤ 2 - √3 := by
    nlinarith [sqrt_three_mul_self, Real.sqrt_nonneg 3]
  rw [h, ofReal_log hpos]

/-- The shape `(1 - (2 + √3) i) / 2` lies in the lower half plane. -/
theorem lowerRight_im_right : ((1 - (2 + √3 : ℝ) * I) / 2).im < 0 := by
  simp
  nlinarith [sqrt_three_mul_self, Real.sqrt_nonneg 3]

/-- The shapes `((1 + (2 - √3) i) / 2, (1 - (2 + √3) i) / 2)`, the second in the lower half plane,
satisfy the gluing equation `z w (z - 1) (w - 1) = 1`. -/
theorem lowerRight_gluing :
    ((1 + (2 - √3 : ℝ) * I) / 2) * ((1 - (2 + √3 : ℝ) * I) / 2) *
      ((1 + (2 - √3 : ℝ) * I) / 2 - 1) * ((1 - (2 + √3 : ℝ) * I) / 2 - 1) = 1 := by
  apply Complex.ext
  · simp
    nlinarith [sqrt_three_mul_self]
  · simp
    nlinarith [sqrt_three_mul_self]

/-- The holonomy `w (1 - z)` of the meridian is `-i = exp (-π i / 2)`. -/
theorem lowerRight_meridian :
    log (((1 - (2 + √3 : ℝ) * I) / 2) * (1 - (1 + (2 - √3 : ℝ) * I) / 2)) =
      (-(Real.pi / 2) : ℝ) * I := by
  rw [← log_cos_add_sin_mul_I (θ := -(Real.pi / 2)) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]), Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  congr 1
  apply Complex.ext
  · simp
    nlinarith [sqrt_three_mul_self]
  · simp
    ring

/-- The shapes `((1 - (2 - √3) i) / 2, (1 - (2 + √3) i) / 2)`, both in the lower half plane,
satisfy the gluing equation `z w (z - 1) (w - 1) = 1`. -/
theorem lower_gluing :
    ((1 - (2 - √3 : ℝ) * I) / 2) * ((1 - (2 + √3 : ℝ) * I) / 2) *
      ((1 - (2 - √3 : ℝ) * I) / 2 - 1) * ((1 - (2 + √3 : ℝ) * I) / 2 - 1) = 1 := by
  apply Complex.ext
  · simp
    nlinarith [sqrt_three_mul_self]
  · simp
    nlinarith [sqrt_three_mul_self]

/-- The holonomy `w (1 - z)` of the meridian is `exp (-π i / 3)`. -/
theorem lower_meridian :
    log (((1 - (2 + √3 : ℝ) * I) / 2) * (1 - (1 - (2 - √3 : ℝ) * I) / 2)) =
      (-(Real.pi / 3) : ℝ) * I := by
  rw [← log_cos_add_sin_mul_I (θ := -(Real.pi / 3)) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]), Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  congr 1
  apply Complex.ext
  · simp
    nlinarith [sqrt_three_mul_self]
  · simp
    ring

/-! ### The shapes `((-1 + √7 i) / 4, (5 + √7 i) / 2)` -/

/-- The shape `(5 + √7 i) / 2` lies in the upper half plane. -/
theorem double_im_right : 0 < ((5 + (√7 : ℝ) * I) / 2).im := by
  simp

/-- The shapes `((-1 + √7 i) / 4, (5 + √7 i) / 2)` do not satisfy the gluing equation: the
product is `5 - √7 i`. -/
theorem double_not_gluing :
    ((-1 + (√7 : ℝ) * I) / 4) * ((5 + (√7 : ℝ) * I) / 2) *
      ((-1 + (√7 : ℝ) * I) / 4 - 1) * ((5 + (√7 : ℝ) * I) / 2 - 1) ≠ 1 := by
  intro h
  have h2 := congrArg Complex.im h
  simp at h2
  have h7 : (0 : ℝ) < √7 := Real.sqrt_pos.2 (by norm_num)
  nlinarith [sqrt_seven_mul_self]

/-- The holonomy `w (1 - z)` of the meridian is `4`. -/
theorem double_meridian :
    log (((5 + (√7 : ℝ) * I) / 2) * (1 - (-1 + (√7 : ℝ) * I) / 4)) = (Real.log 4 : ℝ) := by
  have h : ((5 + (√7 : ℝ) * I) / 2) * (1 - (-1 + (√7 : ℝ) * I) / 4) = ((4 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
      nlinarith [sqrt_seven_mul_self]
    · simp
      ring
  rw [h, ofReal_log (by norm_num)]

/-! ### Shapes in the upper half plane -/

/-- For shapes `z`, `w` in the upper half plane that satisfy the gluing equation, the logarithms
`u = log (w (1 - z))` and `v = 2 log (z (1 - z))` are linearly independent over the real numbers
as soon as some real combination `p u + q v` is `2 π i`: otherwise both would be purely
imaginary, which forces `w = z` and then `z (1 - z) = 1`, the complete structure, where both
vanish. -/
theorem linearIndependent_of_combination_eq {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (hg : z * w * (z - 1) * (w - 1) = 1) {p q : ℝ}
    (h : (p : ℂ) * log (w * (1 - z)) + q * (2 * log (z * (1 - z))) = 2 * Real.pi * I) :
    LinearIndependent ℝ ![log (w * (1 - z)), 2 * log (z * (1 - z))] := by
  rw [linearIndependent_pair_iff_det_ne_zero]
  intro hD
  have hz0 : z ≠ 0 := fun h0 => by rw [h0] at hz; simp at hz
  have hw0 : w ≠ 0 := fun h0 => by rw [h0] at hw; simp at hw
  have hz1 : 1 - z ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0
    simp at this
    exact hz.ne' this
  have h1 : p * (log (w * (1 - z))).re + q * (2 * log (z * (1 - z))).re = 0 := by
    have := congrArg Complex.re h
    simpa using this
  have h2 : p * (log (w * (1 - z))).im + q * (2 * log (z * (1 - z))).im = 2 * Real.pi := by
    have := congrArg Complex.im h
    simpa using this
  have ha : (log (w * (1 - z))).re = 0 := by
    have h3 : (log (w * (1 - z))).re * (2 * Real.pi) = 0 := by
      rw [← h2]
      linear_combination q * hD + (log (w * (1 - z))).im * h1
    exact (mul_eq_zero.1 h3).resolve_right (by positivity)
  have hb : (2 * log (z * (1 - z))).re = 0 := by
    have h3 : (2 * log (z * (1 - z))).re * (2 * Real.pi) = 0 := by
      rw [← h2]
      linear_combination (-p) * hD + (2 * log (z * (1 - z))).im * h1
    exact (mul_eq_zero.1 h3).resolve_right (by positivity)
  have hn1 : ‖w‖ * ‖1 - z‖ = 1 := by
    rw [← norm_mul]
    rw [log_re] at ha
    exact Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 (mul_ne_zero hw0 hz1)) ha
  have hn2 : ‖z‖ * ‖1 - z‖ = 1 := by
    rw [← norm_mul]
    have hb' : Real.log ‖z * (1 - z)‖ = 0 := by
      have : (2 * log (z * (1 - z))).re = 2 * Real.log ‖z * (1 - z)‖ := by
        simp [log_re]
      linarith
    exact Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 (mul_ne_zero hz0 hz1)) hb'
  have hn3 : ‖z‖ * ‖w‖ * ‖1 - z‖ * ‖w - 1‖ = 1 := by
    have := congrArg norm hg
    rwa [norm_mul, norm_mul, norm_mul, norm_one, norm_sub_rev z 1] at this
  have hc : 0 < ‖1 - z‖ := norm_pos_iff.2 hz1
  have hzw : ‖z‖ = ‖w‖ := by
    have : (‖z‖ - ‖w‖) * ‖1 - z‖ = 0 := by linarith
    rcases mul_eq_zero.1 this with h3 | h3
    · linarith
    · exact absurd h3 hc.ne'
  have hzw1 : ‖w - 1‖ = ‖1 - z‖ := by
    have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have : ‖w‖ * (‖w - 1‖ - ‖1 - z‖) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h3 | h3
    · exact absurd h3 hw'.ne'
    · linarith
  have hs1 : z.re * z.re + z.im * z.im = w.re * w.re + w.im * w.im := by
    have := congrArg (fun t : ℝ => t ^ 2) hzw
    simpa only [Complex.sq_norm, Complex.normSq_apply] using this
  have hs2 : (w.re - 1) * (w.re - 1) + w.im * w.im =
      (1 - z.re) * (1 - z.re) + z.im * z.im := by
    have := congrArg (fun t : ℝ => t ^ 2) hzw1
    simpa only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, one_re, one_im, zero_sub,
      neg_mul_neg, sub_zero] using this
  have hre : z.re = w.re := by linarith
  have him : z.im = w.im := by
    have : (z.im - w.im) * (z.im + w.im) = 0 := by rw [hre] at hs1; linarith
    rcases mul_eq_zero.1 this with h3 | h3
    · linarith
    · linarith
  have hwz : w = z := Complex.ext hre.symm him.symm
  rw [hwz] at hg h2
  have ht : (z * (1 - z)) * (z * (1 - z)) = 1 := by linear_combination hg
  rcases mul_self_eq_one_iff.1 ht with h3 | h3
  · rw [h3, log_one] at h2
    simp at h2
  · have hi := congrArg Complex.im h3
    have hr := congrArg Complex.re h3
    simp at hi hr
    have hre2 : z.re = 1 / 2 := by
      have : z.im * (1 - 2 * z.re) = 0 := by linarith
      rcases mul_eq_zero.1 this with h4 | h4
      · exact absurd h4 hz.ne'
      · linarith
    rw [hre2] at hr
    nlinarith [mul_self_nonneg z.im]

/-! ### Real shapes that do not satisfy the gluing equation -/

/-- The principal logarithm of `-2`. -/
theorem log_neg_two : log (-2 : ℂ) = (Real.log 2 : ℝ) + Real.pi * I := by
  have h : (-2 : ℂ) = exp ((Real.log 2 : ℝ) + Real.pi * I) := by
    rw [exp_add, exp_pi_mul_I, ← ofReal_exp, Real.exp_log (by norm_num)]
    push_cast
    ring
  have him : (((Real.log 2 : ℝ) : ℂ) + Real.pi * I).im = Real.pi := by
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, add_zero,
      zero_add]
  rw [h, log_exp]
  · rw [him]
    linarith [Real.pi_pos]
  · rw [him]

end Hyperbolic.FigureEightShapes
