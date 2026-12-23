/-
The holomorphic identification of the strip `[0, 1] × ℝ` with the closed unit disk without the
points `i` and `-i`.
-/
import Canon.Lemmas.HeegaardFloer.Translation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The strip and the disk

The map `ψ w = -i (e^{iπw} - i) / (e^{iπw} + i)` identifies the strip `0 ≤ Re w ≤ 1` of the
complex plane holomorphically with the closed unit disk without the points `i` and `-i`.  It
sends the line `Re w = 1` to the open half circle of positive real part and the line `Re w = 0`
to the half circle of negative real part, and `ψ (w + i t)` tends to `-i` for `t → -∞` and to
`i` for `t → +∞`.  Its inverse is `z ↦ log (i (1 + i z) / (1 - i z)) / (iπ)`.

The translation `w ↦ w + i t` of the strip corresponds to the automorphism
`z ↦ (z - i c) / (1 + i c z)` of the disk with `c = -tanh (π t / 2)`.

## Main definitions

* `HeegaardFloer.halfPlanePoint z`: the complex number `i (1 + i z) / (1 - i z)`.
* `HeegaardFloer.stripMap w`: the point `-i (e^{iπw} - i) / (e^{iπw} + i)` of the disk.
* `HeegaardFloer.stripInv z`: the point `log (i (1 + i z) / (1 - i z)) / (iπ)` of the strip.

## Main results

* `HeegaardFloer.halfPlanePoint_stripMap`, `HeegaardFloer.stripMap_stripInv`: the two maps are
  inverse to each other.
* `HeegaardFloer.norm_stripMap_lt`, `HeegaardFloer.norm_stripMap_of_re_eq_one`,
  `HeegaardFloer.norm_stripMap_of_re_eq_zero`: the images of the open strip and of its two lines.
* `HeegaardFloer.tendsto_stripMap_atTop`, `HeegaardFloer.tendsto_stripMap_atBot`: the two ends.
* `HeegaardFloer.hasDerivAt_stripMap`, `HeegaardFloer.differentiableOn_stripInv`: the maps are
  complex differentiable.
* `HeegaardFloer.stripMap_add_mul_I`: translations of the strip are automorphisms of the disk.
-/

open Complex Metric Filter Topology
open scoped Real

namespace HeegaardFloer

/-- The point `i (1 + i z) / (1 - i z)` of the closed upper half plane that corresponds to the
point `z` of the closed unit disk: `-i` and `i` correspond to `∞` and `0`, the half circle of
positive real part to the negative real numbers and the half circle of negative real part to the
positive real numbers. -/
noncomputable def halfPlanePoint (z : ℂ) : ℂ :=
  I * (1 + I * z) / (1 - I * z)

/-- The imaginary part of `i (1 + i z) / (1 - i z)` is `(1 - |z|²) / |1 - i z|²`. -/
theorem im_halfPlanePoint (z : ℂ) :
    (halfPlanePoint z).im = (1 - normSq z) / normSq (1 - I * z) := by
  rw [halfPlanePoint, div_im]
  simp [normSq_apply]
  ring

/-- The real part of `i (1 + i z) / (1 - i z)` is `-2 Re z / |1 - i z|²`. -/
theorem re_halfPlanePoint (z : ℂ) :
    (halfPlanePoint z).re = -2 * z.re / normSq (1 - I * z) := by
  rw [halfPlanePoint, div_re]
  simp [normSq_apply]
  ring

/-- For `z ≠ -i`, the number `1 - i z` is not zero. -/
theorem one_sub_I_mul_ne_zero {z : ℂ} (hz : z ≠ -I) : 1 - I * z ≠ 0 := by
  intro h
  apply hz
  linear_combination I * h + z * I_mul_I

/-- In the open unit disk, `i (1 + i z) / (1 - i z)` has positive imaginary part. -/
theorem im_halfPlanePoint_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (halfPlanePoint z).im := by
  have hne : 1 - I * z ≠ 0 := one_sub_I_mul_ne_zero fun h => by simp [h] at hz
  rw [im_halfPlanePoint]
  refine div_pos ?_ (normSq_pos.2 hne)
  rw [normSq_eq_norm_sq]
  nlinarith [norm_nonneg z]

/-- The point `z ≠ -i` is recovered from `p = i (1 + i z) / (1 - i z)` as
`-i (p - i) / (p + i)`. -/
theorem eq_of_halfPlanePoint {z : ℂ} (hz : z ≠ -I) :
    z = -I * (halfPlanePoint z - I) / (halfPlanePoint z + I) := by
  have hne := one_sub_I_mul_ne_zero hz
  have h1 : halfPlanePoint z - I = -2 * z / (1 - I * z) := by
    rw [halfPlanePoint, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
    linear_combination (2 * z) * I_mul_I
  have h2 : halfPlanePoint z + I = 2 * I / (1 - I * z) := by
    rw [halfPlanePoint, eq_div_iff hne, add_mul, div_mul_cancel₀ _ hne]
    ring
  rw [h1, h2, mul_div_assoc, div_div_div_cancel_right₀ hne, mul_div_assoc', eq_div_iff (by simp)]
  ring

/-- The map `z ↦ (z - i c) / (1 + i c z)` multiplies `i (1 + i z) / (1 - i z)` by the positive
number `(1 + c) / (1 - c)`. -/
theorem halfPlanePoint_diskTranslationFun {c : ℝ} (hc : |c| < 1) {z : ℂ}
    (hD : 1 + I * c * z ≠ 0) :
    halfPlanePoint (diskTranslationFun c z) = ((1 + c) / (1 - c) : ℝ) * halfPlanePoint z := by
  have hc1 := abs_lt.1 hc
  have h1c : (1 : ℂ) - c ≠ 0 := by
    have : (1 : ℝ) - c ≠ 0 := by linarith
    exact_mod_cast this
  have hTD : diskTranslationFun c z * (1 + I * c * z) = z - I * c := by
    rw [diskTranslationFun, div_mul_cancel₀ _ hD]
  have hnum : (1 + I * diskTranslationFun c z) * (1 + I * c * z) = (1 + c) * (1 + I * z) := by
    linear_combination I * hTD - (c : ℂ) * I_mul_I
  have hden : (1 - I * diskTranslationFun c z) * (1 + I * c * z) = (1 - c) * (1 - I * z) := by
    linear_combination (-I) * hTD + (c : ℂ) * I_mul_I
  rw [halfPlanePoint, halfPlanePoint, eq_div_of_mul_eq hD hnum, eq_div_of_mul_eq hD hden]
  push_cast
  by_cases hz1 : 1 - I * z = 0
  · simp [hz1]
  · field_simp

/-- The complex derivative of `z ↦ (z - i c) / (1 + i c z)` is `(1 - c²) / (1 + i c z)²`. -/
theorem hasDerivAt_diskTranslationFun (c : ℝ) {z : ℂ} (hz : 1 + I * c * z ≠ 0) :
    HasDerivAt (diskTranslationFun c) ((1 - c ^ 2) / (1 + I * c * z) ^ 2) z := by
  have h1 : HasDerivAt (fun z : ℂ => z - I * c) 1 z := (hasDerivAt_id z).sub_const _
  have h2 : HasDerivAt (fun z : ℂ => 1 + I * c * z) (I * c) z := by
    have h := ((hasDerivAt_id' z).const_mul (I * (c : ℂ))).const_add 1
    rwa [mul_one] at h
  have key : (1 - (c : ℂ) ^ 2) / (1 + I * c * z) ^ 2 =
      (1 * (1 + I * c * z) - (z - I * c) * (I * c)) / (1 + I * c * z) ^ 2 := by
    congr 1
    linear_combination (-(c : ℂ) ^ 2) * I_mul_I
  rw [key]
  exact h1.div h2 hz

/-- The identity `(1 - i τ z) (1 + i c z) = (1 - c) (1 - i z)` for
`τ z = (z - i c) / (1 + i c z)`. -/
theorem one_sub_I_mul_diskTranslationFun (c : ℝ) {z : ℂ} (hD : 1 + I * c * z ≠ 0) :
    (1 - I * diskTranslationFun c z) * (1 + I * c * z) = (1 - c) * (1 - I * z) := by
  have hTD : diskTranslationFun c z * (1 + I * c * z) = z - I * c := by
    rw [diskTranslationFun, div_mul_cancel₀ _ hD]
  linear_combination (-I) * hTD + (c : ℂ) * I_mul_I

/-! ### The map of the strip onto the disk -/

/-- The point `-i (e^{iπw} - i) / (e^{iπw} + i)` of the closed unit disk that corresponds to the
point `w` of the strip `0 ≤ Re w ≤ 1`. -/
noncomputable def stripMap (w : ℂ) : ℂ :=
  -I * (cexp (π * I * w) - I) / (cexp (π * I * w) + I)

/-- The real part of `e^{iπw}` is `e^{-π Im w} cos (π Re w)`. -/
theorem re_exp_pi_I_mul (w : ℂ) :
    (cexp (π * I * w)).re = Real.exp (-(π * w.im)) * Real.cos (π * w.re) := by
  rw [exp_re]
  simp

/-- The imaginary part of `e^{iπw}` is `e^{-π Im w} sin (π Re w)`. -/
theorem im_exp_pi_I_mul (w : ℂ) :
    (cexp (π * I * w)).im = Real.exp (-(π * w.im)) * Real.sin (π * w.re) := by
  rw [exp_im]
  simp

/-- On the strip `0 ≤ Re w ≤ 1` the number `e^{iπw}` is not `-i`. -/
theorem exp_pi_I_mul_add_I_ne_zero {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) :
    cexp (π * I * w) + I ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  rw [add_im, im_exp_pi_I_mul, I_im, zero_im] at him
  have hsin : 0 ≤ Real.sin (π * w.re) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h0)
      (by nlinarith [Real.pi_pos])
  have := mul_nonneg (Real.exp_pos (-(π * w.im))).le hsin
  linarith

/-- The argument of `e^{iπw}` is `π Re w` for `-1 < Re w ≤ 1`. -/
theorem arg_exp_pi_I_mul {w : ℂ} (h0 : -1 < w.re) (h1 : w.re ≤ 1) :
    arg (cexp (π * I * w)) = π * w.re := by
  rw [arg_exp]
  have him : (π * I * w).im = π * w.re := by simp
  rw [him, toIocMod_eq_self]
  constructor
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-- The map of the strip onto the disk followed by `z ↦ i (1 + i z) / (1 - i z)` is
`w ↦ e^{iπw}`. -/
theorem halfPlanePoint_stripMap {w : ℂ} (hE : cexp (π * I * w) + I ≠ 0) :
    halfPlanePoint (stripMap w) = cexp (π * I * w) := by
  have h1 : 1 + I * stripMap w = 2 * cexp (π * I * w) / (cexp (π * I * w) + I) := by
    rw [stripMap, eq_div_iff hE, add_mul, mul_assoc I, div_mul_cancel₀ _ hE]
    linear_combination (-(cexp (π * I * w) - I)) * I_mul_I
  have h2 : 1 - I * stripMap w = 2 * I / (cexp (π * I * w) + I) := by
    rw [stripMap, eq_div_iff hE, sub_mul, mul_assoc I, div_mul_cancel₀ _ hE]
    linear_combination (cexp (π * I * w) - I) * I_mul_I
  rw [halfPlanePoint, h1, h2, mul_div_assoc, div_div_div_cancel_right₀ hE, mul_div_assoc',
    div_eq_iff (by simp)]
  ring

/-- The image of a point of the strip is not `-i`. -/
theorem stripMap_ne_neg_I {w : ℂ} (hE : cexp (π * I * w) + I ≠ 0) : stripMap w ≠ -I := by
  intro h
  have h2 : 1 - I * stripMap w = 2 * I / (cexp (π * I * w) + I) := by
    rw [stripMap, eq_div_iff hE, sub_mul, mul_assoc I, div_mul_cancel₀ _ hE]
    linear_combination (cexp (π * I * w) - I) * I_mul_I
  rw [h] at h2
  have h3 : (1 : ℂ) - I * -I = 0 := by linear_combination I_mul_I
  rw [h3, eq_comm, div_eq_zero_iff] at h2
  rcases h2 with h2 | h2
  · simp at h2
  · exact hE h2

/-- The squared modulus of the image of `w`: `1 - |ψ w|²` is a positive multiple of the
imaginary part of `e^{iπw}`. -/
theorem one_sub_normSq_stripMap {w : ℂ} (hE : cexp (π * I * w) + I ≠ 0) :
    1 - normSq (stripMap w) = (cexp (π * I * w)).im * normSq (1 - I * stripMap w) := by
  have hne := one_sub_I_mul_ne_zero (stripMap_ne_neg_I hE)
  rw [← halfPlanePoint_stripMap hE, im_halfPlanePoint, div_mul_cancel₀ _ (normSq_pos.2 hne).ne']

/-- The real part of the image of `w` is a negative multiple of the real part of `e^{iπw}`. -/
theorem re_stripMap {w : ℂ} (hE : cexp (π * I * w) + I ≠ 0) :
    -2 * (stripMap w).re = (cexp (π * I * w)).re * normSq (1 - I * stripMap w) := by
  have hne := one_sub_I_mul_ne_zero (stripMap_ne_neg_I hE)
  rw [← halfPlanePoint_stripMap hE, re_halfPlanePoint, div_mul_cancel₀ _ (normSq_pos.2 hne).ne']

/-- The open strip `0 < Re w < 1` is sent into the open unit disk. -/
theorem norm_stripMap_lt {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) : ‖stripMap w‖ < 1 := by
  have hE := exp_pi_I_mul_add_I_ne_zero h0.le h1.le
  have hne := one_sub_I_mul_ne_zero (stripMap_ne_neg_I hE)
  have h := one_sub_normSq_stripMap hE
  rw [im_exp_pi_I_mul] at h
  have hsin : 0 < Real.sin (π * w.re) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])
  have hpos : 0 < 1 - normSq (stripMap w) := by
    rw [h]
    exact mul_pos (mul_pos (Real.exp_pos _) hsin) (normSq_pos.2 hne)
  rw [normSq_eq_norm_sq] at hpos
  nlinarith [norm_nonneg (stripMap w)]

/-- The closed strip `0 ≤ Re w ≤ 1` is sent into the closed unit disk. -/
theorem norm_stripMap_le {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) : ‖stripMap w‖ ≤ 1 := by
  have hE := exp_pi_I_mul_add_I_ne_zero h0 h1
  have h := one_sub_normSq_stripMap hE
  rw [im_exp_pi_I_mul] at h
  have hsin : 0 ≤ Real.sin (π * w.re) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h0) (by nlinarith [Real.pi_pos])
  have hpos : 0 ≤ 1 - normSq (stripMap w) := by
    rw [h]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hsin) (normSq_nonneg _)
  rw [normSq_eq_norm_sq] at hpos
  nlinarith [norm_nonneg (stripMap w)]

/-- The line `Re w = 1` is sent into the unit circle. -/
theorem norm_stripMap_of_re_eq_one {w : ℂ} (h : w.re = 1) : ‖stripMap w‖ = 1 := by
  have hE := exp_pi_I_mul_add_I_ne_zero (w := w) (by rw [h]; exact zero_le_one) h.le
  have h' := one_sub_normSq_stripMap hE
  rw [im_exp_pi_I_mul, h, mul_one, Real.sin_pi, mul_zero, zero_mul, normSq_eq_norm_sq] at h'
  nlinarith [norm_nonneg (stripMap w)]

/-- The line `Re w = 1` is sent to points of positive real part. -/
theorem re_stripMap_pos_of_re_eq_one {w : ℂ} (h : w.re = 1) : 0 < (stripMap w).re := by
  have hE := exp_pi_I_mul_add_I_ne_zero (w := w) (by rw [h]; exact zero_le_one) h.le
  have hne := one_sub_I_mul_ne_zero (stripMap_ne_neg_I hE)
  have h' := re_stripMap hE
  rw [re_exp_pi_I_mul, h, mul_one, Real.cos_pi] at h'
  have := mul_pos (Real.exp_pos (-(π * w.im))) (normSq_pos.2 hne)
  nlinarith

/-- The line `Re w = 0` is sent into the unit circle. -/
theorem norm_stripMap_of_re_eq_zero {w : ℂ} (h : w.re = 0) : ‖stripMap w‖ = 1 := by
  have hE := exp_pi_I_mul_add_I_ne_zero (w := w) h.ge (by rw [h]; exact zero_le_one)
  have h' := one_sub_normSq_stripMap hE
  rw [im_exp_pi_I_mul, h, mul_zero, Real.sin_zero, mul_zero, zero_mul, normSq_eq_norm_sq] at h'
  nlinarith [norm_nonneg (stripMap w)]

/-- The line `Re w = 0` is sent to points of negative real part. -/
theorem re_stripMap_neg_of_re_eq_zero {w : ℂ} (h : w.re = 0) : (stripMap w).re < 0 := by
  have hE := exp_pi_I_mul_add_I_ne_zero (w := w) h.ge (by rw [h]; exact zero_le_one)
  have hne := one_sub_I_mul_ne_zero (stripMap_ne_neg_I hE)
  have h' := re_stripMap hE
  rw [re_exp_pi_I_mul, h, mul_zero, Real.cos_zero, mul_one] at h'
  have := mul_pos (Real.exp_pos (-(π * w.im))) (normSq_pos.2 hne)
  nlinarith

/-- The complex derivative of the map of the strip onto the disk is
`2πi e^{iπw} / (e^{iπw} + i)²`. -/
theorem hasDerivAt_stripMap {w : ℂ} (hE : cexp (π * I * w) + I ≠ 0) :
    HasDerivAt stripMap (2 * π * I * cexp (π * I * w) / (cexp (π * I * w) + I) ^ 2) w := by
  have hexp : HasDerivAt (fun w : ℂ => cexp (π * I * w)) (cexp (π * I * w) * (π * I)) w := by
    have h := (hasDerivAt_id' w).const_mul ((π : ℂ) * I)
    rw [mul_one] at h
    exact h.cexp
  have hnum : HasDerivAt (fun w : ℂ => -I * (cexp (π * I * w) - I))
      (-I * (cexp (π * I * w) * (π * I))) w := (hexp.sub_const I).const_mul (-I)
  have hden : HasDerivAt (fun w : ℂ => cexp (π * I * w) + I) (cexp (π * I * w) * (π * I)) w :=
    hexp.add_const I
  have key : 2 * π * I * cexp (π * I * w) / (cexp (π * I * w) + I) ^ 2 =
      (-I * (cexp (π * I * w) * (π * I)) * (cexp (π * I * w) + I) -
        -I * (cexp (π * I * w) - I) * (cexp (π * I * w) * (π * I))) /
        (cexp (π * I * w) + I) ^ 2 := by
    congr 1
    linear_combination (2 * π * I * cexp (π * I * w)) * I_mul_I
  rw [key]
  exact hnum.div hden hE

/-- The complex derivative of the map of the strip onto the disk does not vanish. -/
theorem deriv_stripMap_ne_zero {w : ℂ} (hE : cexp (π * I * w) + I ≠ 0) :
    2 * π * I * cexp (π * I * w) / (cexp (π * I * w) + I) ^ 2 ≠ 0 := by
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero)
    (exp_ne_zero _)) (pow_ne_zero 2 hE)
  exact_mod_cast Real.pi_ne_zero

/-! ### The map of the disk onto the strip -/

/-- The point `log (i (1 + i z) / (1 - i z)) / (iπ)` of the strip that corresponds to the point
`z` of the unit disk. -/
noncomputable def stripInv (z : ℂ) : ℂ :=
  log (halfPlanePoint z) / (π * I)

/-- The real part of the point of the strip is the argument of `i (1 + i z) / (1 - i z)` divided
by `π`. -/
theorem re_stripInv (z : ℂ) : (stripInv z).re = arg (halfPlanePoint z) / π := by
  have h : stripInv z = -I * log (halfPlanePoint z) / π := by
    rw [stripInv, div_eq_div_iff (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero)
      (by exact_mod_cast Real.pi_ne_zero)]
    linear_combination ((π : ℂ) * log (halfPlanePoint z)) * I_mul_I
  rw [h, div_ofReal_re]
  simp [log_im]

/-- A point of the open unit disk corresponds to a point of the open strip: its real part is
positive. -/
theorem re_stripInv_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (stripInv z).re := by
  rw [re_stripInv]
  exact div_pos (by
    rcases (arg_nonneg_iff.2 (im_halfPlanePoint_pos hz).le).lt_or_eq with h | h
    · exact h
    · exact absurd (arg_eq_zero_iff.1 h.symm).2 (im_halfPlanePoint_pos hz).ne') Real.pi_pos

/-- A point of the open unit disk corresponds to a point of the open strip: its real part is
less than one. -/
theorem re_stripInv_lt_one {z : ℂ} (hz : ‖z‖ < 1) : (stripInv z).re < 1 := by
  rw [re_stripInv, div_lt_one Real.pi_pos]
  rcases (arg_le_pi (halfPlanePoint z)).lt_or_eq with h | h
  · exact h
  · exact absurd (arg_eq_pi_iff.1 h).2 (im_halfPlanePoint_pos hz).ne'

/-- The exponential `e^{iπw}` of the point `w` of the strip that corresponds to `z` is
`i (1 + i z) / (1 - i z)`. -/
theorem exp_pi_I_mul_stripInv {z : ℂ} (hz : halfPlanePoint z ≠ 0) :
    cexp (π * I * stripInv z) = halfPlanePoint z := by
  rw [stripInv, mul_div_cancel₀ _ (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero),
    exp_log hz]

/-- The map of the disk onto the strip followed by the map of the strip onto the disk is the
identity of the open unit disk. -/
theorem stripMap_stripInv {z : ℂ} (hz : ‖z‖ < 1) : stripMap (stripInv z) = z := by
  have hp : halfPlanePoint z ≠ 0 := fun h => by
    have := im_halfPlanePoint_pos hz
    rw [h] at this
    simp at this
  have hne : z ≠ -I := fun h => by simp [h] at hz
  rw [stripMap, exp_pi_I_mul_stripInv hp]
  exact (eq_of_halfPlanePoint hne).symm

/-- The map of the disk onto the strip is complex differentiable in the open unit disk. -/
theorem differentiableOn_stripInv : DifferentiableOn ℂ stripInv (ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have hne : 1 - I * z ≠ 0 := one_sub_I_mul_ne_zero fun h => by simp [h] at hz
  have hd : DifferentiableAt ℂ halfPlanePoint z := by
    unfold halfPlanePoint
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) hne
  have hs : halfPlanePoint z ∈ slitPlane :=
    mem_slitPlane_iff.2 (Or.inr (im_halfPlanePoint_pos hz).ne')
  exact ((hd.clog hs).div_const _).differentiableWithinAt

/-! ### The two ends of the strip -/

/-- Along every line `t ↦ w + i t` of the strip, the image in the disk tends to `i` for
`t → +∞`. -/
theorem tendsto_stripMap_atTop (w : ℂ) :
    Tendsto (fun t : ℝ => stripMap (w + t * I)) atTop (𝓝 I) := by
  have hE : Tendsto (fun t : ℝ => cexp (π * I * (w + t * I))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h : (fun t : ℝ => ‖cexp (π * I * (w + t * I))‖) =
        fun t : ℝ => Real.exp (-(π * w.im)) * Real.exp (-(π * t)) := by
      funext t
      rw [norm_exp, ← Real.exp_add]
      congr 1
      simp
      ring
    rw [h]
    have h2 : Tendsto (fun t : ℝ => Real.exp (-(π * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop Real.pi_pos)
    simpa using h2.const_mul (Real.exp (-(π * w.im)))
  have hc : ContinuousAt (fun E : ℂ => -I * (E - I) / (E + I)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
  have h := hc.tendsto.comp hE
  have hval : -I * ((0 : ℂ) - I) / (0 + I) = I := by
    rw [div_eq_iff (by simp)]
    ring
  rw [hval] at h
  exact h

/-- Along every line `t ↦ w + i t` of the strip, the image in the disk tends to `-i` for
`t → -∞`. -/
theorem tendsto_stripMap_atBot (w : ℂ) :
    Tendsto (fun t : ℝ => stripMap (w + t * I)) atBot (𝓝 (-I)) := by
  have hE : Tendsto (fun t : ℝ => cexp (-(π * I * (w + t * I)))) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h : (fun t : ℝ => ‖cexp (-(π * I * (w + t * I)))‖) =
        fun t : ℝ => Real.exp (π * w.im) * Real.exp (π * t) := by
      funext t
      rw [norm_exp, ← Real.exp_add]
      congr 1
      simp
      ring
    rw [h]
    have h2 : Tendsto (fun t : ℝ => Real.exp (π * t)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot Real.pi_pos)
    simpa using h2.const_mul (Real.exp (π * w.im))
  have hc : ContinuousAt (fun F : ℂ => -I * (1 - I * F) / (1 + I * F)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
  have h := hc.tendsto.comp hE
  have hval : -I * ((1 : ℂ) - I * 0) / (1 + I * 0) = -I := by simp
  rw [hval] at h
  refine h.congr fun t => ?_
  have hne : cexp (π * I * (w + t * I)) ≠ 0 := exp_ne_zero _
  simp only [Function.comp_apply, stripMap, exp_neg]
  generalize cexp (π * I * (w + t * I)) = E at hne
  by_cases hE' : E + I = 0
  · have : E = -I := by linear_combination hE'
    rw [this]
    simp
  · have hne2 : (1 : ℂ) + I * E⁻¹ ≠ 0 := by
      have : (1 : ℂ) + I * E⁻¹ = (E + I) / E := by field_simp
      rw [this]
      exact div_ne_zero hE' hne
    rw [div_eq_div_iff hne2 hE']
    field_simp

/-! ### Translations of the strip -/

/-- The translation `w ↦ w + i t` of the strip is the automorphism `z ↦ (z - i c) / (1 + i c z)`
of the disk with `c = -tanh (π t / 2)`. -/
theorem stripMap_add_mul_I (t : ℝ) {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) :
    stripMap (w + t * I) = diskTranslationFun (-Real.tanh (π * t / 2)) (stripMap w) := by
  have hc : |-Real.tanh (π * t / 2)| < 1 := by
    rw [abs_neg]
    exact Real.abs_tanh_lt_one _
  have hE := exp_pi_I_mul_add_I_ne_zero h0 h1
  have hE' : cexp (π * I * (w + t * I)) + I ≠ 0 :=
    exp_pi_I_mul_add_I_ne_zero (by simpa using h0) (by simpa using h1)
  have hD := one_add_I_mul_ne_zero hc (norm_stripMap_le h0 h1)
  have hne1 : stripMap (w + t * I) ≠ -I := stripMap_ne_neg_I hE'
  have hne2 : diskTranslationFun (-Real.tanh (π * t / 2)) (stripMap w) ≠ -I := by
    intro h
    have key := one_sub_I_mul_diskTranslationFun (-Real.tanh (π * t / 2)) hD
    rw [h] at key
    have h3 : (1 : ℂ) - I * -I = 0 := by linear_combination I_mul_I
    rw [h3, zero_mul, eq_comm, mul_eq_zero] at key
    rcases key with key | key
    · have h4 : (1 : ℝ) - -Real.tanh (π * t / 2) = 0 := by exact_mod_cast key
      have := Real.neg_one_lt_tanh (π * t / 2)
      linarith
    · exact one_sub_I_mul_ne_zero (stripMap_ne_neg_I hE) key
  have hratio : (1 + -Real.tanh (π * t / 2)) / (1 - -Real.tanh (π * t / 2)) =
      Real.exp (-(π * t)) := by
    have hx : Real.exp (-(π * t)) = Real.exp (-(π * t / 2)) * Real.exp (-(π * t / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hy : Real.exp (π * t / 2) * Real.exp (-(π * t / 2)) = 1 := by
      rw [← Real.exp_add]
      simp
    have ha : 0 < Real.exp (π * t / 2) := Real.exp_pos _
    have hb : 0 < Real.exp (-(π * t / 2)) := Real.exp_pos _
    rw [Real.tanh_eq, hx]
    generalize Real.exp (π * t / 2) = a at hy ha
    generalize Real.exp (-(π * t / 2)) = b at hy hb
    have hpos : 0 < a + b := add_pos ha hb
    have e1 : 1 + -((a - b) / (a + b)) = 2 * b / (a + b) := by
      field_simp
      ring
    have e2 : 1 - -((a - b) / (a + b)) = 2 * a / (a + b) := by
      field_simp
      ring
    rw [e1, e2, div_div_div_cancel_right₀ hpos.ne', div_eq_iff (by positivity)]
    linear_combination (-2 * b) * hy
  have hP : halfPlanePoint (stripMap (w + t * I)) =
      halfPlanePoint (diskTranslationFun (-Real.tanh (π * t / 2)) (stripMap w)) := by
    rw [halfPlanePoint_stripMap hE', halfPlanePoint_diskTranslationFun hc hD,
      halfPlanePoint_stripMap hE, hratio, mul_add, Complex.exp_add, mul_comm (cexp _)]
    congr 1
    rw [ofReal_exp]
    congr 1
    push_cast
    linear_combination (π * t : ℂ) * I_mul_I
  rw [eq_of_halfPlanePoint hne1, eq_of_halfPlanePoint hne2, hP]

end HeegaardFloer
