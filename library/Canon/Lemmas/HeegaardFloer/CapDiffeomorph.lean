/-
A diffeomorphism of the plane that carries the half disc to the cap.
-/
import Canon.Lemmas.HeegaardFloer.CapModel
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# A diffeomorphism of the plane that carries the half disc to the cap

The real axis meets the unit circle at right angles, at `-1` and `1`.  The line of imaginary
part `1 / 2` meets it at the corners `capLeft` and `capRight` of the cap, at the angles `π / 3`
and `2π / 3`.  This file gives a smooth map of the plane onto itself, with a smooth inverse, that
carries the first pair of curves to the second:

`F (x + i y) = a(y) x + i φ(y)`, with `φ(y) = y - (3/4) √(y² + (5/12)²) + 13/16`.

The function `φ` is an increasing bijection of the real line with `φ(-1) = -1`, `φ(0) = 1 / 2`
and `φ(1) = 1`, and the positive function `a` is chosen so that
`a(y)² (1 - y²) = 1 - φ(y)²`; then `|F z|² - 1 = a(y)² (|z|² - 1)`, so `F` preserves the unit
circle.  It fixes `-i` and sends `-1` and `1` to the corners of the cap.

## Main definitions

* `HeegaardFloer.PlaneModel.capFun`, `HeegaardFloer.PlaneModel.capInv`: the map `F` and its
  inverse.
* `HeegaardFloer.PlaneModel.capDiffeomorph`: the map `F` as a diffeomorphism of `ℂ^1`, for the
  real smooth structure.
* `HeegaardFloer.PlaneModel.capStructure`: the almost complex structure of `ℂ^1` that `F` makes
  of multiplication by `i`, as a constant path.

## Main results

* `HeegaardFloer.PlaneModel.capInv_mem_of_mem_cap`,
  `HeegaardFloer.PlaneModel.capInv_mem_of_off_cap`: the inverse of `F` carries the open cap
  into the open upper half of the unit disc, and the points off the closed cap and off the
  curves to points off the closed half disc and off the curves.
* `HeegaardFloer.PlaneModel.det_fderiv_capFun_pos`,
  `HeegaardFloer.PlaneModel.det_fderiv_capInv_pos`: the map `F` and its inverse preserve the
  orientation of the plane.
* `HeegaardFloer.PlaneModel.hasMultiplicity_comp_of_det_pos`: an injective continuous map of the
  plane with a derivative of positive determinant at a point carries a disk of multiplicity `n`
  at the point to a disk of multiplicity `n` at its image.
* `HeegaardFloer.PlaneModel.hasMultiplicity_capDiffeomorph_comp_iff`: a disk and its image under
  the diffeomorphism have the same multiplicities at a point and at its image.
-/

open scoped Manifold ContDiff Real

open Complex Metric

noncomputable section

namespace HeegaardFloer

namespace PlaneModel

/-! ### The height function -/

/-- The number `√(y² + (5/12)²)`. -/
def capRoot (y : ℝ) : ℝ :=
  √(y ^ 2 + 25 / 144)

/-- The square of `capRoot y` is `y² + (5/12)²`. -/
theorem capRoot_sq (y : ℝ) : capRoot y ^ 2 = y ^ 2 + 25 / 144 :=
  Real.sq_sqrt (by positivity)

/-- The number `capRoot y` is positive. -/
theorem capRoot_pos (y : ℝ) : 0 < capRoot y :=
  Real.sqrt_pos.2 (by positivity)

/-- The number `capRoot y` is larger than `|y|`. -/
theorem abs_lt_capRoot (y : ℝ) : |y| < capRoot y := by
  rw [capRoot, Real.lt_sqrt (abs_nonneg y), sq_abs]
  linarith

/-- The function `capRoot` is smooth. -/
theorem contDiff_capRoot : ContDiff ℝ ∞ capRoot :=
  ContDiff.sqrt (by fun_prop) fun y => by positivity

/-- The value of `capRoot` at `0` is `5 / 12`. -/
theorem capRoot_zero : capRoot 0 = 5 / 12 := by
  rw [capRoot, show (0 : ℝ) ^ 2 + 25 / 144 = (5 / 12) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- The value of `capRoot` at `1` is `13 / 12`. -/
theorem capRoot_one : capRoot 1 = 13 / 12 := by
  rw [capRoot, show (1 : ℝ) ^ 2 + 25 / 144 = (13 / 12) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- The value of `capRoot` at `-1` is `13 / 12`. -/
theorem capRoot_neg_one : capRoot (-1) = 13 / 12 := by
  rw [capRoot, show (-1 : ℝ) ^ 2 + 25 / 144 = (13 / 12) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- The height `φ(y) = y - (3/4) √(y² + (5/12)²) + 13/16` of the image of the horizontal line of
height `y`. -/
def capHeight (y : ℝ) : ℝ :=
  y - 3 / 4 * capRoot y + 13 / 16

/-- The inverse of the height function. -/
def capDepth (u : ℝ) : ℝ :=
  16 / 7 * (u - 13 / 16 + 3 / 4 * √((u - 13 / 16) ^ 2 + 175 / 2304))

/-- The height function sends `0` to `1 / 2`: the real axis goes to the line of imaginary
part `1 / 2`. -/
theorem capHeight_zero : capHeight 0 = 1 / 2 := by
  rw [capHeight, capRoot_zero]
  norm_num

/-- The height function fixes `1`. -/
theorem capHeight_one : capHeight 1 = 1 := by
  rw [capHeight, capRoot_one]
  norm_num

/-- The height function fixes `-1`. -/
theorem capHeight_neg_one : capHeight (-1) = -1 := by
  rw [capHeight, capRoot_neg_one]
  norm_num

/-- The function `capDepth` is a left inverse of the height function. -/
theorem capDepth_capHeight (y : ℝ) : capDepth (capHeight y) = y := by
  have h0 := abs_nonneg y
  have h1 := abs_lt_capRoot y
  have h2 := le_abs_self y
  have h3 : (capHeight y - 13 / 16) ^ 2 + 175 / 2304 = (capRoot y - 3 / 4 * y) ^ 2 := by
    rw [capHeight]
    linear_combination (-7 / 16 : ℝ) * capRoot_sq y
  rw [capDepth, h3, Real.sqrt_sq (by linarith), capHeight]
  ring

/-- The function `capDepth` is a right inverse of the height function. -/
theorem capHeight_capDepth (u : ℝ) : capHeight (capDepth u) = u := by
  set t := u - 13 / 16 with ht
  set r := √(t ^ 2 + 175 / 2304) with hr
  have hr2 : r ^ 2 = t ^ 2 + 175 / 2304 := Real.sq_sqrt (by positivity)
  have hr0 : |t| < r := by
    rw [hr, Real.lt_sqrt (abs_nonneg t), sq_abs]
    linarith
  have h0 := abs_nonneg t
  have h1 := neg_abs_le t
  have h2 : capRoot (capDepth u) = 16 / 7 * (3 / 4 * t + r) := by
    rw [capRoot, capDepth, ← ht, ← hr,
      show (16 / 7 * (t + 3 / 4 * r)) ^ 2 + 25 / 144 = (16 / 7 * (3 / 4 * t + r)) ^ 2 by
        linear_combination (-16 / 7 : ℝ) * hr2]
    exact Real.sqrt_sq (by linarith)
  rw [capHeight, h2, capDepth, ← ht, ← hr]
  linarith

/-- The height function is smooth. -/
theorem contDiff_capHeight : ContDiff ℝ ∞ capHeight :=
  (contDiff_id.sub (contDiff_const.mul contDiff_capRoot)).add contDiff_const

/-- The inverse of the height function is smooth. -/
theorem contDiff_capDepth : ContDiff ℝ ∞ capDepth :=
  contDiff_const.mul ((contDiff_id.sub contDiff_const).add (contDiff_const.mul
    (ContDiff.sqrt (by fun_prop) fun u => by positivity)))

/-! ### The width function -/

/-- The factor `(1 - φ(y)) / (1 - y)`, written without a division by zero. -/
def capAlpha (y : ℝ) : ℝ :=
  1 - 3 / 4 * (1 + y) / (capRoot y + 13 / 12)

/-- The factor `(1 + φ(y)) / (1 + y)`, written without a division by zero. -/
def capBeta (y : ℝ) : ℝ :=
  1 + 3 / 4 * (1 - y) / (capRoot y + 13 / 12)

/-- The factor `capAlpha y` times `1 - y` is `1 - φ(y)`. -/
theorem one_sub_mul_capAlpha (y : ℝ) : (1 - y) * capAlpha y = 1 - capHeight y := by
  have h : capRoot y + 13 / 12 ≠ 0 := (add_pos (capRoot_pos y) (by norm_num)).ne'
  have h1 : 3 / 4 * (1 + y) / (capRoot y + 13 / 12) * (1 - y) =
      -(3 / 4) * (capRoot y - 13 / 12) := by
    rw [div_mul_eq_mul_div, div_eq_iff h]
    linear_combination (3 / 4 : ℝ) * capRoot_sq y
  rw [capAlpha, capHeight]
  linear_combination -h1

/-- The factor `capBeta y` times `1 + y` is `1 + φ(y)`. -/
theorem one_add_mul_capBeta (y : ℝ) : (1 + y) * capBeta y = 1 + capHeight y := by
  have h : capRoot y + 13 / 12 ≠ 0 := (add_pos (capRoot_pos y) (by norm_num)).ne'
  have h1 : 3 / 4 * (1 - y) / (capRoot y + 13 / 12) * (1 + y) =
      -(3 / 4) * (capRoot y - 13 / 12) := by
    rw [div_mul_eq_mul_div, div_eq_iff h]
    linear_combination (3 / 4 : ℝ) * capRoot_sq y
  rw [capBeta, capHeight]
  linear_combination h1

/-- The factor `capAlpha y` is positive. -/
theorem capAlpha_pos (y : ℝ) : 0 < capAlpha y := by
  have h := capRoot_pos y
  have h1 := abs_lt_capRoot y
  have h2 := le_abs_self y
  have h3 := abs_nonneg y
  rw [capAlpha, sub_pos, div_lt_one (by linarith)]
  linarith

/-- The factor `capBeta y` is positive. -/
theorem capBeta_pos (y : ℝ) : 0 < capBeta y := by
  have h := capRoot_pos y
  have h1 := abs_lt_capRoot y
  have h2 := le_abs_self y
  have h3 := abs_nonneg y
  have h4 : -1 < 3 / 4 * (1 - y) / (capRoot y + 13 / 12) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  rw [capBeta]
  linarith

/-- The function `capAlpha` is smooth. -/
theorem contDiff_capAlpha : ContDiff ℝ ∞ capAlpha :=
  contDiff_const.sub ((contDiff_const.mul (contDiff_const.add contDiff_id)).div
    (contDiff_capRoot.add contDiff_const) fun y => by
      have := capRoot_pos y
      positivity)

/-- The function `capBeta` is smooth. -/
theorem contDiff_capBeta : ContDiff ℝ ∞ capBeta :=
  contDiff_const.add ((contDiff_const.mul (contDiff_const.sub contDiff_id)).div
    (contDiff_capRoot.add contDiff_const) fun y => by
      have := capRoot_pos y
      positivity)

/-- The factor `a(y)` by which the horizontal line of height `y` is stretched: the positive
number with `a(y)² (1 - y²) = 1 - φ(y)²`. -/
def capWidth (y : ℝ) : ℝ :=
  √(capAlpha y * capBeta y)

/-- The width `a(y)` is positive. -/
theorem capWidth_pos (y : ℝ) : 0 < capWidth y :=
  Real.sqrt_pos.2 (mul_pos (capAlpha_pos y) (capBeta_pos y))

/-- The square of the width `a(y)` is the product of the factors `capAlpha y` and `capBeta y`. -/
theorem capWidth_sq (y : ℝ) : capWidth y ^ 2 = capAlpha y * capBeta y :=
  Real.sq_sqrt (mul_pos (capAlpha_pos y) (capBeta_pos y)).le

/-- The relation `a(y)² (1 - y²) = 1 - φ(y)²` between the width and the height. -/
theorem capWidth_sq_mul (y : ℝ) : capWidth y ^ 2 * (1 - y ^ 2) = 1 - capHeight y ^ 2 := by
  rw [capWidth_sq]
  linear_combination ((1 + y) * capBeta y) * one_sub_mul_capAlpha y +
    (1 - capHeight y) * one_add_mul_capBeta y

/-- The width function is smooth. -/
theorem contDiff_capWidth : ContDiff ℝ ∞ capWidth :=
  ContDiff.sqrt (contDiff_capAlpha.mul contDiff_capBeta) fun y =>
    (mul_pos (capAlpha_pos y) (capBeta_pos y)).ne'

/-- On the real axis the width is `cos (π / 6)`, half the length of the chord of the cap. -/
theorem capWidth_zero : capWidth 0 = Real.cos (π / 6) := by
  have h : capAlpha 0 * capBeta 0 = (√3 / 2) ^ 2 := by
    rw [capAlpha, capBeta, capRoot_zero, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [capWidth, h, Real.sqrt_sq (by positivity), Real.cos_pi_div_six]

/-! ### The map of the plane -/

/-- The map `F (x + i y) = a(y) x + i φ(y)` of the plane. -/
def capFun (z : ℂ) : ℂ :=
  ((capWidth z.im * z.re : ℝ) : ℂ) + ((capHeight z.im : ℝ) : ℂ) * I

/-- The inverse of the map `capFun`. -/
def capInv (z : ℂ) : ℂ :=
  ((z.re / capWidth (capDepth z.im) : ℝ) : ℂ) + ((capDepth z.im : ℝ) : ℂ) * I

/-- The real part of `capFun z` is the real part of `z` times the width at the height of `z`. -/
@[simp]
theorem capFun_re (z : ℂ) : (capFun z).re = capWidth z.im * z.re := by
  simp [capFun]

/-- The imaginary part of `capFun z` is the height function at the imaginary part of `z`. -/
@[simp]
theorem capFun_im (z : ℂ) : (capFun z).im = capHeight z.im := by
  simp [capFun]

/-- The real part of `capInv z` is the real part of `z` divided by the width at the height of
`capInv z`. -/
@[simp]
theorem capInv_re (z : ℂ) : (capInv z).re = z.re / capWidth (capDepth z.im) := by
  simp [capInv]

/-- The imaginary part of `capInv z` is the inverse of the height function at the imaginary part
of `z`. -/
@[simp]
theorem capInv_im (z : ℂ) : (capInv z).im = capDepth z.im := by
  simp [capInv]

/-- The map `capInv` is a left inverse of `capFun`. -/
theorem capInv_capFun (z : ℂ) : capInv (capFun z) = z := by
  apply Complex.ext
  · rw [capInv_re, capFun_im, capFun_re, capDepth_capHeight,
      mul_div_cancel_left₀ _ (capWidth_pos _).ne']
  · rw [capInv_im, capFun_im, capDepth_capHeight]

/-- The map `capInv` is a right inverse of `capFun`. -/
theorem capFun_capInv (z : ℂ) : capFun (capInv z) = z := by
  apply Complex.ext
  · rw [capFun_re, capInv_im, capInv_re, mul_div_cancel₀ _ (capWidth_pos _).ne']
  · rw [capFun_im, capInv_im, capHeight_capDepth]

/-- The map `capFun` is smooth as a map of the real plane. -/
theorem contDiff_capFun : ContDiff ℝ ∞ capFun := by
  have him : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  have hre : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  exact (Complex.ofRealCLM.contDiff.comp ((contDiff_capWidth.comp him).mul hre)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_capHeight.comp him)).mul contDiff_const)

/-- The map `capInv` is smooth as a map of the real plane. -/
theorem contDiff_capInv : ContDiff ℝ ∞ capInv := by
  have him : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  have hre : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have hd : ContDiff ℝ ∞ fun z : ℂ => capDepth z.im := contDiff_capDepth.comp him
  exact (Complex.ofRealCLM.contDiff.comp (hre.div (contDiff_capWidth.comp hd) fun z =>
    (capWidth_pos _).ne')).add ((Complex.ofRealCLM.contDiff.comp hd).mul contDiff_const)

/-- The map `capFun` changes the square of the distance to the unit circle by a positive
factor. -/
theorem normSq_capFun_sub_one (z : ℂ) :
    Complex.normSq (capFun z) - 1 = capWidth z.im ^ 2 * (Complex.normSq z - 1) := by
  rw [Complex.normSq_apply, Complex.normSq_apply, capFun_re, capFun_im]
  linear_combination capWidth_sq_mul z.im

/-- The map `capFun` preserves the unit circle. -/
theorem norm_capFun_eq_one_iff (z : ℂ) : ‖capFun z‖ = 1 ↔ ‖z‖ = 1 := by
  have h := normSq_capFun_sub_one z
  have hw := capWidth_pos z.im
  have key : ∀ w : ℂ, ‖w‖ = 1 ↔ Complex.normSq w - 1 = 0 := fun w => by
    rw [sub_eq_zero, Complex.normSq_eq_norm_sq,
      pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero]
  rw [key, key, h, mul_eq_zero]
  exact ⟨fun h => h.resolve_left (pow_ne_zero 2 hw.ne'), fun h => Or.inr h⟩

/-- The map `capFun` carries the real axis, and nothing else, to the line of imaginary part
`1 / 2`. -/
theorem capFun_im_eq_half_iff (z : ℂ) : (capFun z).im = 1 / 2 ↔ z.im = 0 := by
  rw [capFun_im]
  constructor
  · intro h
    rw [← capDepth_capHeight z.im, h, ← capHeight_zero, capDepth_capHeight]
  · intro h
    rw [h, capHeight_zero]

/-- The height function takes the values above `1 / 2` at the positive numbers. -/
theorem half_lt_capHeight_iff (y : ℝ) : 1 / 2 < capHeight y ↔ 0 < y := by
  have h1 := capRoot_pos y
  have h2 := capRoot_sq y
  rw [capHeight]
  constructor
  · intro h
    by_contra hy
    push Not at hy
    nlinarith
  · intro hy
    by_contra h
    push Not at h
    nlinarith

/-- The height function takes the values below `1 / 2` at the negative numbers. -/
theorem capHeight_lt_half_iff (y : ℝ) : capHeight y < 1 / 2 ↔ y < 0 := by
  have h1 := half_lt_capHeight_iff y
  have h2 : capHeight y = 1 / 2 ↔ y = 0 := by
    constructor
    · intro h
      rw [← capDepth_capHeight y, h, ← capHeight_zero, capDepth_capHeight]
    · intro h
      rw [h, capHeight_zero]
  constructor
  · intro h
    rcases lt_trichotomy y 0 with hy | hy | hy
    · exact hy
    · exact absurd (h2.2 hy) h.ne
    · exact absurd (h1.2 hy) (not_lt.2 h.le)
  · intro hy
    rcases lt_trichotomy (capHeight y) (1 / 2) with h | h | h
    · exact h
    · exact absurd (h2.1 h) hy.ne
    · exact absurd (h1.1 h) (not_lt.2 hy.le)

/-- The map `capFun` preserves the open unit disc. -/
theorem norm_capFun_lt_one_iff (z : ℂ) : ‖capFun z‖ < 1 ↔ ‖z‖ < 1 := by
  have h := normSq_capFun_sub_one z
  have hw : 0 < capWidth z.im ^ 2 := pow_pos (capWidth_pos z.im) 2
  have key : ∀ w : ℂ, ‖w‖ < 1 ↔ Complex.normSq w - 1 < 0 := fun w => by
    rw [sub_neg, Complex.normSq_eq_norm_sq, sq_lt_one_iff₀ (norm_nonneg w)]
  rw [key, key, h]
  exact ⟨fun h => neg_of_mul_neg_right h hw.le, fun h => mul_neg_of_pos_of_neg hw h⟩

/-- The map `capFun` preserves the outside of the closed unit disc. -/
theorem one_lt_norm_capFun_iff (z : ℂ) : 1 < ‖capFun z‖ ↔ 1 < ‖z‖ := by
  have h1 := norm_capFun_lt_one_iff z
  have h2 := norm_capFun_eq_one_iff z
  constructor
  · intro h
    rcases lt_trichotomy ‖z‖ 1 with hz | hz | hz
    · exact absurd (h1.2 hz) (not_lt.2 h.le)
    · exact absurd (h2.2 hz) h.ne'
    · exact hz
  · intro hz
    rcases lt_trichotomy ‖capFun z‖ 1 with h | h | h
    · exact absurd (h1.1 h) (not_lt.2 hz.le)
    · exact absurd (h2.1 h) hz.ne'
    · exact h

/-- The inverse of the map `capFun` carries the open cap, the part of the open unit disc above
the line of imaginary part `1 / 2`, into the open upper half of the unit disc. -/
theorem capInv_mem_of_mem_cap {p : ℂ} (hp : ‖p‖ < 1) (hpi : 1 / 2 < p.im) :
    ‖capInv p‖ < 1 ∧ 0 < (capInv p).im := by
  have h := capFun_capInv p
  refine ⟨(norm_capFun_lt_one_iff _).1 (by rw [h]; exact hp),
    (half_lt_capHeight_iff _).1 ?_⟩
  rw [← capFun_im, h]
  exact hpi

/-- The inverse of the map `capFun` carries the part of the open unit disc below the line of
imaginary part `1 / 2` into the open lower half of the unit disc, and the points outside the
closed unit disc and off this line to points outside the closed unit disc and off the real
axis. -/
theorem capInv_mem_of_off_cap {p : ℂ}
    (hp : ‖p‖ < 1 ∧ p.im < 1 / 2 ∨ 1 < ‖p‖ ∧ p.im ≠ 1 / 2) :
    ‖capInv p‖ < 1 ∧ (capInv p).im < 0 ∨ 1 < ‖capInv p‖ ∧ (capInv p).im ≠ 0 := by
  have h := capFun_capInv p
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨(norm_capFun_lt_one_iff _).1 (by rw [h]; exact h1),
      (capHeight_lt_half_iff _).1 ?_⟩
    rw [← capFun_im, h]
    exact h2
  · refine Or.inr ⟨(one_lt_norm_capFun_iff _).1 (by rw [h]; exact h1), fun h0 => h2 ?_⟩
    rw [← h]
    exact (capFun_im_eq_half_iff _).2 h0

/-- The map `capFun` fixes `-i`. -/
theorem capFun_neg_I : capFun (-I) = -I := by
  apply Complex.ext
  · simp
  · simp [capHeight_neg_one]

/-- The map `capInv` fixes `-i`. -/
theorem capInv_neg_I : capInv (-I) = -I := by
  have h := capInv_capFun (-I)
  rwa [capFun_neg_I] at h

/-- The map `capFun` sends `1` to the right corner of the cap. -/
theorem capFun_one : capFun 1 = capRight := by
  apply Complex.ext
  · rw [capFun_re, re_capRight]
    simp [capWidth_zero]
  · rw [capFun_im, im_capRight]
    simp [capHeight_zero]

/-- The map `capFun` sends `-1` to the left corner of the cap. -/
theorem capFun_neg_one : capFun (-1) = capLeft := by
  apply Complex.ext
  · rw [capFun_re, re_capLeft]
    simp [capWidth_zero]
  · rw [capFun_im, im_capLeft]
    simp [capHeight_zero]

/-! ### The derivative of the map -/

/-- The derivative of `capRoot` at `y` is `y / capRoot y`. -/
theorem hasDerivAt_capRoot (y : ℝ) : HasDerivAt capRoot (y / capRoot y) y := by
  have h : HasDerivAt (fun y : ℝ => y ^ 2 + 25 / 144) (2 * y) y := by
    simpa using ((hasDerivAt_id y).pow 2).add_const (25 / 144 : ℝ)
  have h2 := h.sqrt (by positivity)
  have e : 2 * y / (2 * √(y ^ 2 + 25 / 144)) = y / capRoot y := by
    rw [capRoot, mul_div_mul_left _ _ two_ne_zero]
  rw [← e]
  exact h2

/-- The derivative of the height function at `y` is `1 - (3/4) y / capRoot y`. -/
theorem hasDerivAt_capHeight (y : ℝ) :
    HasDerivAt capHeight (1 - 3 / 4 * (y / capRoot y)) y := by
  have h := ((hasDerivAt_id y).sub ((hasDerivAt_capRoot y).const_mul (3 / 4 : ℝ))).add_const
    (13 / 16 : ℝ)
  exact h

/-- The derivative of the height function is positive. -/
theorem capHeight_deriv_pos (y : ℝ) : 0 < 1 - 3 / 4 * (y / capRoot y) := by
  have h1 := abs_lt_capRoot y
  have h2 := capRoot_pos y
  have h3 : y / capRoot y < 1 := by
    rw [div_lt_one h2]
    exact lt_of_le_of_lt (le_abs_self y) h1
  linarith

/-- The determinant of a real linear map of the plane, in terms of the images of `1` and
`i`. -/
theorem det_eq_re_mul_im_sub (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L I).im - (L 1).im * (L I).re := by
  have h := LinearMap.det_toMatrix Complex.basisOneI (L : ℂ →ₗ[ℝ] ℂ)
  rw [ContinuousLinearMap.det, ← h, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI,
    ContinuousLinearMap.coe_coe, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp
  ring

/-- The derivative of the map `capFun` has positive determinant: the map preserves the
orientation of the plane. -/
theorem det_fderiv_capFun_pos (w : ℂ) : 0 < (fderiv ℝ capFun w).det := by
  set L := fderiv ℝ capFun w with hLdef
  have hL : HasFDerivAt capFun L w :=
    ((contDiff_capFun.differentiable (by simp)) w).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => capFun (w + t • (1 : ℂ))) (L 1) 0 :=
    HasFDerivAt.hasLineDerivAt hL 1
  have hI : HasDerivAt (fun t : ℝ => capFun (w + t • I)) (L I) 0 :=
    HasFDerivAt.hasLineDerivAt hL I
  have h1re : HasDerivAt (fun t : ℝ => capWidth w.im * (w.re + t)) (L 1).re 0 := by
    have h := (Complex.reCLM.hasFDerivAt (x := capFun (w + (0 : ℝ) • (1 : ℂ)))).comp_hasDerivAt
      (0 : ℝ) h1
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp
  have h1im : HasDerivAt (fun _ : ℝ => capHeight w.im) (L 1).im 0 := by
    have h := (Complex.imCLM.hasFDerivAt (x := capFun (w + (0 : ℝ) • (1 : ℂ)))).comp_hasDerivAt
      (0 : ℝ) h1
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp
  have hIim : HasDerivAt (fun t : ℝ => capHeight (w.im + t)) (L I).im 0 := by
    have h := (Complex.imCLM.hasFDerivAt (x := capFun (w + (0 : ℝ) • I))).comp_hasDerivAt
      (0 : ℝ) hI
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp
  have e1 : (L 1).re = capWidth w.im := by
    refine h1re.unique ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add w.re).const_mul (capWidth w.im)
  have e2 : (L 1).im = 0 := h1im.unique (hasDerivAt_const _ _)
  have e3 : (L I).im = 1 - 3 / 4 * (w.im / capRoot w.im) := by
    refine hIim.unique ?_
    have h := (hasDerivAt_capHeight (w.im + 0)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_add w.im)
    rw [add_zero, mul_one] at h
    exact h
  rw [det_eq_re_mul_im_sub, e1, e2, e3, zero_mul, sub_zero]
  exact mul_pos (capWidth_pos _) (capHeight_deriv_pos _)

/-- The derivative of the inverse of the map `capFun` has positive determinant. -/
theorem det_fderiv_capInv_pos (w : ℂ) : 0 < (fderiv ℝ capInv w).det := by
  have h1 : DifferentiableAt ℝ capFun (capInv w) := (contDiff_capFun.differentiable (by simp)) _
  have h2 : DifferentiableAt ℝ capInv w := (contDiff_capInv.differentiable (by simp)) _
  have h := fderiv_comp w h1 h2
  have hid : (capFun ∘ capInv : ℂ → ℂ) = id := funext capFun_capInv
  rw [hid, fderiv_id] at h
  have hdet : (fderiv ℝ capFun (capInv w)).det * (fderiv ℝ capInv w).det = 1 := by
    have h3 := congrArg ContinuousLinearMap.det h
    have h4 : ((fderiv ℝ capFun (capInv w)).comp (fderiv ℝ capInv w)).det =
        (fderiv ℝ capFun (capInv w)).det * (fderiv ℝ capInv w).det :=
      LinearMap.det_comp _ _
    rw [← h4, ← h3]
    exact LinearMap.det_id
  have hpos := det_fderiv_capFun_pos (capInv w)
  by_contra hneg
  push Not at hneg
  nlinarith

/-! ### The diffeomorphism of `ℂ^1` and the structure that it carries -/

/-- The map `capFun` as a diffeomorphism of `ℂ^1`, for the real smooth structure. -/
def capDiffeomorph : (Fin 1 → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, Fin 1 → ℂ)⟯ (Fin 1 → ℂ) where
  toFun p := fun _ => capFun (p 0)
  invFun p := fun _ => capInv (p 0)
  left_inv p := funext fun k => by
    change capInv (capFun (p 0)) = p k
    rw [capInv_capFun, Subsingleton.elim k 0]
  right_inv p := funext fun k => by
    change capFun (capInv (p 0)) = p k
    rw [capFun_capInv, Subsingleton.elim k 0]
  contMDiff_toFun :=
    (contDiff_pi.2 fun _ => contDiff_capFun.comp (contDiff_apply ℝ ℂ 0)).contMDiff
  contMDiff_invFun :=
    (contDiff_pi.2 fun _ => contDiff_capInv.comp (contDiff_apply ℝ ℂ 0)).contMDiff

/-- The diffeomorphism applies `capFun` to the one coordinate. -/
@[simp]
theorem capDiffeomorph_apply (p : Fin 1 → ℂ) (k : Fin 1) :
    capDiffeomorph p k = capFun (p 0) :=
  rfl

/-- The inverse of the diffeomorphism applies `capInv` to the one coordinate. -/
@[simp]
theorem capDiffeomorph_symm_apply (p : Fin 1 → ℂ) (k : Fin 1) :
    capDiffeomorph.symm p k = capInv (p 0) :=
  rfl

/-- The diffeomorphism sends the point `-1` to the left corner of the cap. -/
theorem capDiffeomorph_neg_one : capDiffeomorph (fun _ => -1) = fun _ => capLeft :=
  funext fun _ => capFun_neg_one

/-- The diffeomorphism sends the point `1` to the right corner of the cap. -/
theorem capDiffeomorph_one : capDiffeomorph (fun _ => 1) = fun _ => capRight :=
  funext fun _ => capFun_one

/-- The diffeomorphism carries the torus of the real axis into the torus of the line of
imaginary part `1 / 2`. -/
theorem mapsTo_capDiffeomorph_line :
    Set.MapsTo capDiffeomorph (torus.model (fun p : Fin 1 → ℂ => p) fun _ => {w : ℂ | w.im = 0})
      (torus.model (fun p : Fin 1 → ℂ => p) fun _ => {w : ℂ | w.im = 1 / 2}) := by
  intro p hp
  rw [torus_eq] at hp ⊢
  exact (capFun_im_eq_half_iff (p 0)).2 hp

/-- The inverse of the diffeomorphism carries the torus of the line of imaginary part `1 / 2`
into the torus of the real axis. -/
theorem mapsTo_capDiffeomorph_symm_line :
    Set.MapsTo capDiffeomorph.symm
      (torus.model (fun p : Fin 1 → ℂ => p) fun _ => {w : ℂ | w.im = 1 / 2})
      (torus.model (fun p : Fin 1 → ℂ => p) fun _ => {w : ℂ | w.im = 0}) := by
  intro p hp
  rw [torus_eq] at hp ⊢
  have h : (capFun (capInv (p 0))).im = 1 / 2 := by
    rw [capFun_capInv]
    exact hp
  exact (capFun_im_eq_half_iff _).1 h

/-- The diffeomorphism carries the torus of the unit circle without the point `-i` into
itself. -/
theorem mapsTo_capDiffeomorph_circle :
    Set.MapsTo capDiffeomorph
      (torus.model (fun p : Fin 1 → ℂ => p) fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I})
      (torus.model (fun p : Fin 1 → ℂ => p) fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) := by
  intro p hp
  rw [torus_eq] at hp ⊢
  refine ⟨(norm_capFun_eq_one_iff _).2 hp.1, fun h => hp.2 ?_⟩
  have h0 : capFun (p 0) = -I := h
  change p 0 = -I
  rw [← capInv_capFun (p 0), h0, capInv_neg_I]

/-- The inverse of the diffeomorphism carries the torus of the unit circle without the point
`-i` into itself. -/
theorem mapsTo_capDiffeomorph_symm_circle :
    Set.MapsTo capDiffeomorph.symm
      (torus.model (fun p : Fin 1 → ℂ => p) fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I})
      (torus.model (fun p : Fin 1 → ℂ => p) fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) := by
  intro p hp
  rw [torus_eq] at hp ⊢
  have h : capFun (capInv (p 0)) = p 0 := capFun_capInv _
  refine ⟨(norm_capFun_eq_one_iff (capInv (p 0))).1 (by rw [h]; exact hp.1), fun h' => hp.2 ?_⟩
  have h0 : capInv (p 0) = -I := h'
  change p 0 = -I
  rw [← h, h0, capFun_neg_I]

/-- The almost complex structure of `ℂ^1` that the diffeomorphism `capDiffeomorph` makes of
multiplication by `i`, as a constant path: at the image of a point `p`, a tangent vector is
carried back to `p`, multiplied by `i` and carried forward again.  A disk is holomorphic for it
exactly when it is the image of a holomorphic disk. -/
def capStructure : ℝ → (Fin 1 → ℂ) → ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) := fun _ p =>
  (fderiv ℝ capDiffeomorph (capDiffeomorph.symm p)).comp
    (((I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ).comp
      (fderiv ℝ capDiffeomorph.symm p))

/-! ### Multiplicities under an orientation preserving map of the plane -/

/-- An injective continuous map of the plane that is differentiable at `w`, with a derivative
of positive determinant there, carries a disk of multiplicity `n` at `w` to a disk of
multiplicity `n` at the image of `w`: the crossings are the same, with the same signs. -/
theorem hasMultiplicity_comp_of_det_pos {f : C(ℂ, ℂ)} (hf : Function.Injective f) {w : ℂ}
    {D : ℂ →L[ℝ] ℂ} (hD : HasFDerivAt f D w) (hdet : 0 < D.det)
    {u : C(closedBall (0 : ℂ) 1, ℂ)} {n : ℤ}
    (h : HasMultiplicity (fun p : Fin 1 → ℂ => p) w (planeDisk u) n) :
    HasMultiplicity (fun p : Fin 1 → ℂ => p) (f w) (planeDisk (f.comp u)) n := by
  have hext : ∀ z, diskExtension (f.comp u) z = f (diskExtension u z) := fun z => by
    unfold diskExtension
    split_ifs <;> rfl
  obtain ⟨Z, ε, hZ, hcr, hn⟩ := hasMultiplicity_iff.1 h
  refine hasMultiplicity_iff.2 ⟨Z, ε, fun z hz => ?_, fun z₀ hz₀ => ?_, hn⟩
  · rw [hext, hf.eq_iff]
    exact hZ z hz
  · obtain ⟨hlt, L, hL, hε, hpos⟩ := hcr z₀ hz₀
    have hw : diskExtension u z₀ = w := (hZ z₀ (mem_closedBall_zero_iff.2 hlt.le)).2 hz₀
    refine ⟨hlt, D.comp L, ?_, hε, ?_⟩
    · have hD' : HasFDerivAt f D (diskExtension u z₀) := by
        rw [hw]
        exact hD
      exact (hD'.comp z₀ hL).congr_of_eventuallyEq (Filter.Eventually.of_forall hext)
    · have hdc : (D.comp L).det = D.det * L.det := LinearMap.det_comp _ _
      rw [hdc, show (ε z₀ : ℝ) * (D.det * L.det) = D.det * (ε z₀ * L.det) by ring]
      exact mul_pos hdet hpos

/-- A disk in the model and its image under the diffeomorphism of the cap have the same
multiplicities at a point and at its image. -/
theorem hasMultiplicity_capDiffeomorph_comp_iff (p : ℂ)
    (U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)) (n : ℤ) :
    HasMultiplicity (fun p : Fin 1 → ℂ => p) (capFun p)
        ((capDiffeomorph.toHomeomorph : C(Fin 1 → ℂ, Fin 1 → ℂ)).comp U) n ↔
      HasMultiplicity (fun p : Fin 1 → ℂ => p) p U n := by
  rw [← planeDisk_eval U]
  set u : C(closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => U z 0, by fun_prop⟩
  set F : C(ℂ, ℂ) := ⟨capFun, contDiff_capFun.continuous⟩ with hF
  set G : C(ℂ, ℂ) := ⟨capInv, contDiff_capInv.continuous⟩ with hG
  have e1 : (capDiffeomorph.toHomeomorph : C(Fin 1 → ℂ, Fin 1 → ℂ)).comp (planeDisk u) =
      planeDisk (F.comp u) := by
    ext z k
    rfl
  rw [e1]
  constructor
  · intro h
    have h2 := hasMultiplicity_comp_of_det_pos (f := G)
      (fun a b hab => by
        have := congrArg capFun hab
        simpa [hG, capFun_capInv] using this)
      ((contDiff_capInv.differentiable (by simp) (capFun p)).hasFDerivAt)
      (det_fderiv_capInv_pos _) h
    have e2 : G.comp (F.comp u) = u := by
      ext z
      exact capInv_capFun _
    have e3 : G (capFun p) = p := capInv_capFun p
    rwa [e2, e3] at h2
  · exact hasMultiplicity_comp_of_det_pos (f := F)
      (fun a b hab => by
        have := congrArg capInv hab
        simpa [hF, capInv_capFun] using this)
      ((contDiff_capFun.differentiable (by simp) p).hasFDerivAt) (det_fderiv_capFun_pos _)

end PlaneModel

end HeegaardFloer
