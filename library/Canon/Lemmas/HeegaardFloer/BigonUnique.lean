/-
Uniqueness of the holomorphic bigon between the real axis and the unit circle.
-/
import Canon.Lemmas.HeegaardFloer.HolomorphicBigon
import Canon.Lemmas.HeegaardFloer.Translation
import Canon.Lemmas.HeegaardFloer.Winding
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The holomorphic bigon is unique

Let `f` be continuous on the closed unit disc and holomorphic inside, real on the arc of the
unit circle of non-negative real part, and of modulus one and different from `-i` on the arc of
non-positive real part.

* If `f (-i) = -1` and `f i = 1`, then `f` is the map `HeegaardFloer.bigonMap` of the disc onto
  the upper half disc, composed with an automorphism `z ↦ (z - i c) / (1 + i c z)` of the disc
  (`HeegaardFloer.ModelDisk.exists_eq_bigonMap_comp_diskTranslationFun`).
* There is no such `f` with `f (-i) = 1` and `f i = -1`
  (`HeegaardFloer.ModelDisk.not_bigon_reversed`).

The proof counts zeros by the winding along the unit circle.  For `ε = ±1` the function
`(1 + f)² - ε i (1 - f)²` has an explicit continuous argument along each of the two arcs.  For
`ε = -1` it does not wind, so it has no zeros, and the quotient `φ` of the function for `ε = 1`
by `-i` times the function for `ε = -1` is defined on the closed disc.  It has modulus one on
the circle and winds once, so it is an automorphism of the disc, and it fixes `-i` and `i`.  As
`w ↦ ((1 + w)² - i (1 - w)²) / ((1 - w)² - i (1 + w)²)` inverts the bigon map up to the
inversion `w ↦ 1 / w`, the function `f` is the bigon map composed with `φ`.  For the reversed
ends the function for `ε = 1` would wind minus once, which a holomorphic function cannot do.
-/

noncomputable section

namespace HeegaardFloer

namespace ModelDisk

open Set Metric Complex

open scoped Real ComplexConjugate

/-- The polynomial `(1 + w)² - ε i (1 - w)²`. -/
def bigonPoly (ε : ℝ) (w : ℂ) : ℂ :=
  (1 + w) ^ 2 - ε * I * (1 - w) ^ 2

/-- The number `|1 + w|² + ε i |1 - w|²`, which for `|w| = 1` is `bigonPoly ε w / w`. -/
def bigonSide (ε : ℝ) (w : ℂ) : ℂ :=
  ((‖1 + w‖ ^ 2 : ℝ) : ℂ) + ε * I * ((‖1 - w‖ ^ 2 : ℝ) : ℂ)

/-- The polynomial `bigonPoly ε` is a continuous function. -/
theorem continuous_bigonPoly (ε : ℝ) : Continuous (bigonPoly ε) := by
  unfold bigonPoly
  fun_prop

/-- The polynomial `bigonPoly ε` is a holomorphic function. -/
theorem differentiable_bigonPoly (ε : ℝ) : Differentiable ℂ (bigonPoly ε) := by
  unfold bigonPoly
  fun_prop

/-- The function `bigonSide ε` is continuous. -/
theorem continuous_bigonSide (ε : ℝ) : Continuous (bigonSide ε) := by
  unfold bigonSide
  fun_prop

/-- On the unit circle the polynomial is `w` times `|1 + w|² + ε i |1 - w|²`. -/
theorem bigonPoly_eq_mul_bigonSide (ε : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    bigonPoly ε w = w * bigonSide ε w := by
  have h1 : w * conj w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    simp
  have h2 : ((‖1 + w‖ ^ 2 : ℝ) : ℂ) = (1 + w) * (1 + conj w) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_add, map_one]
  have h3 : ((‖1 - w‖ ^ 2 : ℝ) : ℂ) = (1 - w) * (1 - conj w) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, map_one]
  rw [bigonPoly, bigonSide, h2, h3]
  linear_combination (-(1 + w) + ε * I * (1 - w)) * h1

/-- At a real number the polynomial does not take a value in the closed negative real axis. -/
theorem bigonPoly_mem_slitPlane {ε : ℝ} (hε : ε ≠ 0) {w : ℂ} (hw : w.im = 0) :
    bigonPoly ε w ∈ slitPlane := by
  have hre : (bigonPoly ε w).re = (1 + w.re) ^ 2 := by
    simp [bigonPoly, pow_two, hw]
  have him : (bigonPoly ε w).im = -ε * (1 - w.re) ^ 2 := by
    simp [bigonPoly, pow_two, hw]
  rw [Complex.mem_slitPlane_iff, hre, him]
  by_cases h : 1 + w.re = 0
  · right
    have h2 : 1 - w.re = 2 := by linarith
    rw [h2]
    simpa using hε
  · left
    positivity

/-- The number `|1 + w|² + ε i |1 - w|²` does not lie in the closed negative real axis. -/
theorem bigonSide_mem_slitPlane {ε : ℝ} (hε : ε ≠ 0) (w : ℂ) : bigonSide ε w ∈ slitPlane := by
  have hre : (bigonSide ε w).re = ‖1 + w‖ ^ 2 := by
    simp [bigonSide, -Complex.ofReal_pow]
  have him : (bigonSide ε w).im = ε * ‖1 - w‖ ^ 2 := by
    simp [bigonSide, -Complex.ofReal_pow]
  rw [Complex.mem_slitPlane_iff, hre, him]
  by_cases h : 1 + w = 0
  · right
    have h2 : 1 - w = 2 := by linear_combination (-1 : ℂ) * h
    rw [h2]
    simpa using hε
  · left
    have := norm_pos_iff.2 h
    positivity

/-! ### The winding of the polynomial along the boundary -/

/-- Let `f` be real on the arc of the unit circle of non-negative real part, and of modulus one
and different from `-i` on the arc of non-positive real part.  Then the number of turns of
`(1 + f)² - ε i (1 - f)²` along the unit circle is read off from the values of `f` at `-i` and
`i`: on the first arc the function stays off the negative real axis, and on the second arc it is
`f` times a number off the negative real axis, while `-i f` stays off the negative real axis. -/
theorem hasWinding_bigonPoly {f : ℂ → ℂ} (hc : ContinuousOn f (sphere 0 1))
    (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (f z).im = 0)
    (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → ‖f z‖ = 1 ∧ f z ≠ -I) {ε : ℝ} (hε : ε ≠ 0) {n : ℤ}
    (hn : (arg (bigonPoly ε (f I)) - arg (bigonPoly ε (f (-I)))) +
      ((arg (-I * f (-I)) + arg (bigonSide ε (f (-I)))) -
        (arg (-I * f I) + arg (bigonSide ε (f I)))) = 2 * π * n) :
    HasWinding (fun z => bigonPoly ε (f z)) n := by
  have hmem : ∀ t : ℝ, Complex.exp (t * I) ∈ sphere (0 : ℂ) 1 := fun t => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hfc : Continuous fun t : ℝ => f (Complex.exp (t * I)) :=
    hc.comp_continuous (by fun_prop) hmem
  have hargc : ContinuousOn arg slitPlane := fun z hz =>
    (Complex.continuousAt_arg hz).continuousWithinAt
  have hαt : ∀ t ∈ Icc (-(π / 2)) (π / 2), (f (Complex.exp (t * I))).im = 0 := fun t ht =>
    hα _ (Complex.norm_exp_ofReal_mul_I t) (by
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht)
  have hβt : ∀ t ∈ Icc (π / 2) (3 * π / 2),
      ‖f (Complex.exp (t * I))‖ = 1 ∧ f (Complex.exp (t * I)) ≠ -I := fun t ht =>
    hβ _ (Complex.norm_exp_ofReal_mul_I t) (by
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
  have hslit : ∀ t ∈ Icc (π / 2) (3 * π / 2), -I * f (Complex.exp (t * I)) ∈ slitPlane := by
    intro t ht
    obtain ⟨h1, h2⟩ := hβt t ht
    refine mem_slitPlane_of_norm_eq_one (by rw [norm_mul, norm_neg, norm_I, one_mul, h1])
      fun h => h2 ?_
    have h3 : f (Complex.exp (t * I)) = I * (-I * f (Complex.exp (t * I))) := by
      rw [← mul_assoc]
      simp
    rw [h3, h]
    simp
  refine ⟨fun t => arg (bigonPoly ε (f (Complex.exp (t * I)))),
    fun t => arg (-I * f (Complex.exp (t * I))) + π / 2 +
      arg (bigonSide ε (f (Complex.exp (t * I)))), ?_, ?_, ?_, ?_, ?_⟩
  · exact hargc.comp ((continuous_bigonPoly ε).comp hfc).continuousOn fun t ht =>
      bigonPoly_mem_slitPlane hε (hαt t ht)
  · exact ((hargc.comp (continuous_const.mul hfc).continuousOn hslit).add continuousOn_const).add
      (hargc.comp ((continuous_bigonSide ε).comp hfc).continuousOn fun t _ =>
        bigonSide_mem_slitPlane hε _)
  · intro t ht
    exact exp_arg_mul_I (slitPlane_ne_zero (bigonPoly_mem_slitPlane hε (hαt t ht)))
  · intro t ht
    obtain ⟨h1, -⟩ := hβt t ht
    have hu := slitPlane_ne_zero (hslit t ht)
    have hS := slitPlane_ne_zero (bigonSide_mem_slitPlane hε (f (Complex.exp (t * I))))
    have hS' : ((‖bigonSide ε (f (Complex.exp (t * I)))‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.2 hS
    push_cast
    rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add, exp_arg_mul_I hu, exp_arg_mul_I hS,
      Complex.exp_pi_div_two_mul_I, bigonPoly_eq_mul_bigonSide ε h1, norm_mul, norm_mul, norm_neg,
      norm_I, h1]
    simp only [one_mul, ofReal_one, div_one]
    have hI : -I * f (Complex.exp (t * I)) * I = f (Complex.exp (t * I)) := by
      linear_combination (-(f (Complex.exp (t * I)))) * I_mul_I
    rw [hI, mul_div_assoc]
  · simp only [exp_pi_div_two_mul_I', exp_neg_pi_div_two_mul_I, exp_three_pi_div_two_mul_I]
    linarith

/-! ### Values at the corners -/

/-- The value of `bigonPoly ε` at `1` is `4`. -/
theorem bigonPoly_one (ε : ℝ) : bigonPoly ε 1 = 4 := by
  simp only [bigonPoly, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero]
  norm_num

/-- The value of `bigonPoly ε` at `-1` is `-(4 * ε * I)`. -/
theorem bigonPoly_neg_one (ε : ℝ) : bigonPoly ε (-1) = -(4 * ε * I) := by
  simp only [bigonPoly]
  ring

/-- The value of `bigonSide ε` at `1` is `4`. -/
theorem bigonSide_one (ε : ℝ) : bigonSide ε 1 = 4 := by
  simp only [bigonSide, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, ofReal_zero, mul_zero, add_zero]
  norm_num

/-- The value of `bigonSide ε` at `-1` is `4 * ε * I`. -/
theorem bigonSide_neg_one (ε : ℝ) : bigonSide ε (-1) = 4 * ε * I := by
  simp only [bigonSide, add_neg_cancel, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, ofReal_zero, zero_add, sub_neg_eq_add]
  norm_num
  ring

/-- The argument of the complex number `4` is `0`. -/
theorem arg_four : arg (4 : ℂ) = 0 := by
  have h : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
  rw [h, Complex.arg_ofReal_of_nonneg (by norm_num)]

/-- The argument of the complex number `4 * I` is `π / 2`. -/
theorem arg_four_mul_I : arg (4 * I) = π / 2 := by
  have h : (4 : ℂ) * I = ((4 : ℝ) : ℂ) * I := by norm_num
  rw [h, Complex.arg_real_mul _ (by norm_num), Complex.arg_I]

/-- The argument of the complex number `-(4 * I)` is `-(π / 2)`. -/
theorem arg_neg_four_mul_I : arg (-(4 * I)) = -(π / 2) := by
  have h : -((4 : ℂ) * I) = ((4 : ℝ) : ℂ) * -I := by
    push_cast
    ring
  rw [h, Complex.arg_real_mul _ (by norm_num), Complex.arg_neg_I]

/-- For a function with the boundary conditions of a bigon from `-1` to `1`, the function
`(1 + f)² - i (1 - f)²` winds once along the unit circle. -/
theorem hasWinding_bigonPoly_one {f : ℂ → ℂ} (hc : ContinuousOn f (sphere 0 1))
    (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (f z).im = 0)
    (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → ‖f z‖ = 1 ∧ f z ≠ -I)
    (hm : f (-I) = -1) (hp : f I = 1) : HasWinding (fun z => bigonPoly 1 (f z)) 1 := by
  refine hasWinding_bigonPoly hc hα hβ one_ne_zero ?_
  rw [hm, hp, bigonPoly_one, bigonPoly_neg_one, bigonSide_one, bigonSide_neg_one]
  simp only [ofReal_one, mul_one, mul_neg, neg_neg]
  rw [arg_four, arg_four_mul_I, arg_neg_four_mul_I, Complex.arg_I, Complex.arg_neg_I]
  push_cast
  ring

/-- For a function with the boundary conditions of a bigon from `-1` to `1`, the function
`(1 + f)² + i (1 - f)²` does not wind along the unit circle. -/
theorem hasWinding_bigonPoly_neg_one {f : ℂ → ℂ} (hc : ContinuousOn f (sphere 0 1))
    (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (f z).im = 0)
    (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → ‖f z‖ = 1 ∧ f z ≠ -I)
    (hm : f (-I) = -1) (hp : f I = 1) : HasWinding (fun z => bigonPoly (-1) (f z)) 0 := by
  refine hasWinding_bigonPoly hc hα hβ (by norm_num) ?_
  rw [hm, hp, bigonPoly_one, bigonPoly_neg_one, bigonSide_one, bigonSide_neg_one]
  simp only [ofReal_neg, ofReal_one, mul_neg, mul_one, neg_neg, neg_mul]
  rw [arg_four, arg_four_mul_I, arg_neg_four_mul_I, Complex.arg_I, Complex.arg_neg_I]
  push_cast
  ring

/-- For a function with the boundary conditions of a bigon from `1` to `-1`, the function
`(1 + f)² - i (1 - f)²` would wind minus once along the unit circle. -/
theorem hasWinding_bigonPoly_one_reversed {f : ℂ → ℂ} (hc : ContinuousOn f (sphere 0 1))
    (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (f z).im = 0)
    (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → ‖f z‖ = 1 ∧ f z ≠ -I)
    (hm : f (-I) = 1) (hp : f I = -1) : HasWinding (fun z => bigonPoly 1 (f z)) (-1) := by
  refine hasWinding_bigonPoly hc hα hβ one_ne_zero ?_
  rw [hm, hp, bigonPoly_one, bigonPoly_neg_one, bigonSide_one, bigonSide_neg_one]
  simp only [ofReal_one, mul_one, mul_neg, neg_neg]
  rw [arg_four, arg_four_mul_I, arg_neg_four_mul_I, Complex.arg_I, Complex.arg_neg_I]
  push_cast
  ring

/-- There is no holomorphic bigon from `1` to `-1`: no function that is continuous on the
closed unit disc and holomorphic inside is real on the arc of non-negative real part, of modulus
one and different from `-i` on the arc of non-positive real part, and sends `-i` to `1` and `i`
to `-1`. -/
theorem not_bigon_reversed {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall 0 1))
    (hd : DifferentiableOn ℂ f (ball 0 1))
    (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (f z).im = 0)
    (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → ‖f z‖ = 1 ∧ f z ≠ -I)
    (hm : f (-I) = 1) (hp : f I = -1) : False := by
  have h := hasWinding_bigonPoly_one_reversed (hc.mono sphere_subset_closedBall) hα hβ hm hp
  have := h.nonneg ((continuous_bigonPoly 1).comp_continuousOn hc)
    ((differentiable_bigonPoly 1).comp_differentiableOn hd)
  omega

/-! ### The inverse of the bigon map -/

/-- The two polynomials have the same modulus at a real number. -/
theorem norm_bigonPoly_of_im_eq_zero {w : ℂ} (hw : w.im = 0) :
    ‖bigonPoly 1 w‖ = ‖bigonPoly (-1) w‖ := by
  have hcw : conj w = w := Complex.conj_eq_iff_im.2 hw
  have h : bigonPoly (-1) w = conj (bigonPoly 1 w) := by
    simp only [bigonPoly, map_sub, map_pow, map_add, map_one, map_mul, conj_ofReal, conj_I, hcw]
    push_cast
    ring
  rw [h, RCLike.norm_conj]

/-- The two polynomials have the same modulus at a number of modulus one. -/
theorem norm_bigonPoly_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    ‖bigonPoly 1 w‖ = ‖bigonPoly (-1) w‖ := by
  have h : bigonSide (-1) w = conj (bigonSide 1 w) := by
    simp only [bigonSide, map_add, map_mul, conj_ofReal, conj_I]
    push_cast
    ring
  rw [bigonPoly_eq_mul_bigonSide 1 hw, bigonPoly_eq_mul_bigonSide (-1) hw, norm_mul, norm_mul, h,
    RCLike.norm_conj]

/-- The map `bigonMap` sends `1` to `0`. -/
theorem bigonMap_one : bigonMap 1 = 0 := by
  simp [bigonMap, add_comm]

/-- The polynomial at a quotient `(p - q) / (p + q)`. -/
theorem bigonPoly_sub_div_add (ε : ℝ) {p q : ℂ} (hs : p + q ≠ 0) :
    bigonPoly ε ((p - q) / (p + q)) = 4 * (p ^ 2 - ε * I * q ^ 2) / (p + q) ^ 2 := by
  have h1 : 1 + (p - q) / (p + q) = 2 * p / (p + q) := by
    field_simp
    ring
  have h2 : 1 - (p - q) / (p + q) = 2 * q / (p + q) := by
    field_simp
    ring
  rw [bigonPoly, h1, h2]
  field_simp
  ring

/-- The polynomial for `ε = 1` at the value of the bigon map. -/
theorem bigonPoly_one_bigonMap (z : ℂ) :
    bigonPoly 1 (bigonMap z) =
      8 * z / ((z + I) ^ (2⁻¹ : ℂ) + (1 + I * z) ^ (2⁻¹ : ℂ)) ^ 2 := by
  rw [bigonMap, bigonPoly_sub_div_add 1 (bigonMap_denom_ne_zero z),
    cpow_ofNat_inv_pow (z + I) 2, cpow_ofNat_inv_pow (1 + I * z) 2]
  congr 1
  push_cast
  linear_combination (-4 * z) * I_mul_I

/-- The polynomial for `ε = -1` at the value of the bigon map. -/
theorem bigonPoly_neg_one_bigonMap (z : ℂ) :
    bigonPoly (-1) (bigonMap z) =
      8 * I / ((z + I) ^ (2⁻¹ : ℂ) + (1 + I * z) ^ (2⁻¹ : ℂ)) ^ 2 := by
  rw [bigonMap, bigonPoly_sub_div_add (-1) (bigonMap_denom_ne_zero z),
    cpow_ofNat_inv_pow (z + I) 2, cpow_ofNat_inv_pow (1 + I * z) 2]
  congr 1
  push_cast
  linear_combination (4 * z) * I_mul_I

/-- The polynomial `bigonPoly (-1)` does not vanish at any value of the map `bigonMap`. -/
theorem bigonPoly_neg_one_bigonMap_ne_zero (z : ℂ) : bigonPoly (-1) (bigonMap z) ≠ 0 := by
  rw [bigonPoly_neg_one_bigonMap]
  exact div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (pow_ne_zero 2 (bigonMap_denom_ne_zero z))

/-- The map `w ↦ ((1 + w)² - i (1 - w)²) / ((1 - w)² - i (1 + w)²)` is a left inverse of the
bigon map. -/
theorem bigonPoly_div_bigonMap (z : ℂ) :
    bigonPoly 1 (bigonMap z) / (-I * bigonPoly (-1) (bigonMap z)) = z := by
  have hs := pow_ne_zero 2 (bigonMap_denom_ne_zero z)
  rw [bigonPoly_one_bigonMap, bigonPoly_neg_one_bigonMap]
  generalize ((z + I) ^ (2⁻¹ : ℂ) + (1 + I * z) ^ (2⁻¹ : ℂ)) ^ 2 = S at hs
  have h : -I * (8 * I / S) = 8 / S := by
    field_simp
    linear_combination (-1 : ℂ) * I_mul_I
  rw [h]
  field_simp

/-- The map `w ↦ ((1 + w)² - i (1 - w)²) / ((1 - w)² - i (1 + w)²)` takes the same value at
two points only if they are equal or inverse to each other. -/
theorem sub_mul_one_sub_mul_eq_zero {w₁ w₂ : ℂ} (h₁ : bigonPoly (-1) w₁ ≠ 0)
    (h₂ : bigonPoly (-1) w₂ ≠ 0)
    (h : bigonPoly 1 w₁ / (-I * bigonPoly (-1) w₁) = bigonPoly 1 w₂ / (-I * bigonPoly (-1) w₂)) :
    (w₁ - w₂) * (1 - w₁ * w₂) = 0 := by
  have hI : (-I : ℂ) ≠ 0 := neg_ne_zero.2 I_ne_zero
  rw [div_eq_div_iff (mul_ne_zero hI h₁) (mul_ne_zero hI h₂)] at h
  simp only [bigonPoly] at h
  push_cast at h
  linear_combination (1 / 8 : ℂ) * h +
    (1 / 4 : ℂ) * ((1 + w₁) ^ 2 * (1 - w₂) ^ 2 - (1 + w₂) ^ 2 * (1 - w₁) ^ 2) * I_sq

/-! ### Uniqueness -/

/-- For `|c| < 1` the map `diskTranslationFun c` is continuous on the closed unit disc. -/
theorem continuousOn_diskTranslationFun {c : ℝ} (hc : |c| < 1) :
    ContinuousOn (diskTranslationFun c) (closedBall 0 1) := by
  unfold diskTranslationFun
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz =>
    one_add_I_mul_ne_zero hc (mem_closedBall_zero_iff.1 hz)

/-- For `|c| < 1` the map `diskTranslationFun c` is holomorphic on the open unit disc. -/
theorem differentiableOn_diskTranslationFun {c : ℝ} (hc : |c| < 1) :
    DifferentiableOn ℂ (diskTranslationFun c) (ball 0 1) := by
  unfold diskTranslationFun
  exact DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz =>
    one_add_I_mul_ne_zero hc (mem_ball_zero_iff.1 hz).le

/-- An automorphism `c (z - a) / (1 - conj a z)` of the unit disc that fixes `-i` and `i` is a
translation `z ↦ (z - i t) / (1 + i t z)` with `-1 < t < 1`. -/
theorem exists_eq_diskTranslationFun {a c : ℂ} (ha : ‖a‖ < 1)
    (hp : c * blaschke a I = I) (hm : c * blaschke a (-I) = -I) :
    ∃ t : ℝ, |t| < 1 ∧ ∀ z : ℂ, c * blaschke a z = diskTranslationFun t z := by
  have n1 := one_sub_conj_mul_ne_zero ha (z := I) (by simp)
  have n2 := one_sub_conj_mul_ne_zero ha (z := -I) (by simp)
  rw [blaschke, mul_div_assoc', div_eq_iff n1] at hp
  rw [blaschke, mul_div_assoc', div_eq_iff n2] at hm
  have hc1 : c = 1 := by
    have h : (2 * I) * (c - 1) = 0 := by linear_combination hp - hm
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (mul_ne_zero two_ne_zero I_ne_zero)
    · exact sub_eq_zero.1 h
  have hconj : conj a = -a := by
    rw [hc1] at hp
    linear_combination (-1 : ℂ) * hp + conj a * I_mul_I
  have hare : a.re = 0 := by
    have := congrArg Complex.re hconj
    simp only [conj_re, neg_re] at this
    linarith
  have hac : a = I * (a.im : ℝ) := by
    apply Complex.ext <;> simp [hare]
  refine ⟨a.im, (Complex.abs_im_le_norm a).trans_lt ha, fun z => ?_⟩
  rw [hc1, one_mul, blaschke, diskTranslationFun, hconj]
  conv_lhs => rw [hac]
  congr 1
  ring

/-- **Uniqueness of the holomorphic bigon.**  Let `f` be continuous on the closed unit disc and
holomorphic inside, real on the arc of the unit circle of non-negative real part, and of modulus
one and different from `-i` on the arc of non-positive real part, with `f (-i) = -1` and
`f i = 1`.  Then `f` is the bigon map composed with an automorphism
`z ↦ (z - i c) / (1 + i c z)`, `-1 < c < 1`, of the disc. -/
theorem exists_eq_bigonMap_comp_diskTranslationFun {f : ℂ → ℂ}
    (hc : ContinuousOn f (closedBall 0 1)) (hd : DifferentiableOn ℂ f (ball 0 1))
    (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (f z).im = 0)
    (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → ‖f z‖ = 1 ∧ f z ≠ -I)
    (hm : f (-I) = -1) (hp : f I = 1) :
    ∃ c : ℝ, |c| < 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1, f z = bigonMap (diskTranslationFun c z) := by
  have hcs := hc.mono sphere_subset_closedBall
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  -- the denominator has no zeros
  have hPc : ContinuousOn (fun z => bigonPoly (-1) (f z)) (closedBall 0 1) :=
    (continuous_bigonPoly (-1)).comp_continuousOn hc
  have hPd : DifferentiableOn ℂ (fun z => bigonPoly (-1) (f z)) (ball 0 1) :=
    (differentiable_bigonPoly (-1)).comp_differentiableOn hd
  have hP0 : ∀ z ∈ closedBall (0 : ℂ) 1, bigonPoly (-1) (f z) ≠ 0 :=
    (hasWinding_bigonPoly_neg_one hcs hα hβ hm hp).forall_ne_zero_of_zero hPc hPd
  set N : ℂ → ℂ := fun z => bigonPoly 1 (f z) with hN
  set D : ℂ → ℂ := fun z => -I * bigonPoly (-1) (f z) with hD
  have hNc : ContinuousOn N (closedBall 0 1) := (continuous_bigonPoly 1).comp_continuousOn hc
  have hNd : DifferentiableOn ℂ N (ball 0 1) :=
    (differentiable_bigonPoly 1).comp_differentiableOn hd
  have hDc : ContinuousOn D (closedBall 0 1) := continuousOn_const.mul hPc
  have hDd : DifferentiableOn ℂ D (ball 0 1) := hPd.const_mul (-I)
  have hD0 : ∀ z ∈ closedBall (0 : ℂ) 1, D z ≠ 0 := fun z hz =>
    mul_ne_zero (neg_ne_zero.2 I_ne_zero) (hP0 z hz)
  -- the quotient
  set φ : ℂ → ℂ := fun z => N z / D z with hφ
  have hφc : ContinuousOn φ (closedBall 0 1) := hNc.div hDc hD0
  have hφd : DifferentiableOn ℂ φ (ball 0 1) :=
    hNd.div hDd fun z hz => hD0 z (ball_subset_closedBall hz)
  have hφ1 : ∀ z : ℂ, ‖z‖ = 1 → ‖φ z‖ = 1 := by
    intro z hz
    have hzmem : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    simp only [hφ, hN, hD]
    rw [norm_div, norm_mul, norm_neg, norm_I, one_mul,
      div_eq_one_iff_eq (norm_ne_zero_iff.2 (hP0 z hzmem))]
    rcases le_total 0 z.re with hre | hre
    · exact norm_bigonPoly_of_im_eq_zero (hα z hz hre)
    · exact norm_bigonPoly_of_norm_eq_one (hβ z hz hre).1
  have hφw : HasWinding φ 1 := by
    obtain ⟨m, hm'⟩ := exists_hasWinding (hφc.mono sphere_subset_closedBall) fun z hz h0 => by
      have := hφ1 z hz
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have hDw : HasWinding D 0 := hasWinding_zero_of_forall_ne_zero hDc hD0
    have h1 : HasWinding N (m + 0) := (hm'.mul hDw).congr fun z hz => by
      simp only [hφ]
      exact div_mul_cancel₀ _ (hD0 z (mem_closedBall_zero_iff.2 hz.le))
    have h2 := (hasWinding_bigonPoly_one hcs hα hβ hm hp).unique h1
    have h3 : m = 1 := by omega
    exact h3 ▸ hm'
  -- it is a translation
  obtain ⟨a, c₀, ha, -, hfac⟩ := hφw.exists_eq_blaschke hφc hφd hφ1
  have e1 : φ I = I := by
    simp only [hφ, hN, hD, hp, bigonPoly_one]
    rw [div_eq_iff (mul_ne_zero (neg_ne_zero.2 I_ne_zero) (by norm_num))]
    linear_combination (4 : ℂ) * I_mul_I
  have e2 : φ (-I) = -I := by
    simp only [hφ, hN, hD, hm, bigonPoly_neg_one]
    push_cast
    rw [div_eq_iff (by
      simp only [mul_neg, mul_one, neg_neg, neg_mul]
      intro h
      have h' : (4 : ℂ) * (I * I) = 0 := by linear_combination (-1 : ℂ) * h
      rw [I_mul_I] at h'
      norm_num at h')]
    linear_combination (-4 * I) * I_mul_I
  obtain ⟨c, hc1, hτ⟩ := exists_eq_diskTranslationFun ha
    ((hfac I (by simp)).symm.trans e1) ((hfac (-I) (by simp)).symm.trans e2)
  have hφτ : ∀ z ∈ closedBall (0 : ℂ) 1, φ z = diskTranslationFun c z := fun z hz =>
    (hfac z hz).trans (hτ z)
  -- the bigon map composed with the translation
  set B : ℂ → ℂ := fun z => bigonMap (diskTranslationFun c z) with hB
  have hBc : ContinuousOn B (closedBall 0 1) :=
    continuousOn_bigonMap.comp (continuousOn_diskTranslationFun hc1) fun z hz =>
      mem_closedBall_zero_iff.2 (norm_diskTranslationFun_le hc1 (mem_closedBall_zero_iff.1 hz))
  have hBd : DifferentiableOn ℂ B (ball 0 1) :=
    differentiableOn_bigonMap.comp (differentiableOn_diskTranslationFun hc1) fun z hz =>
      mem_ball_zero_iff.2 (norm_diskTranslationFun_lt hc1 (mem_ball_zero_iff.1 hz))
  have hdich : ∀ z ∈ closedBall (0 : ℂ) 1, (f z - B z) * (1 - f z * B z) = 0 := by
    intro z hz
    refine sub_mul_one_sub_mul_eq_zero (hP0 z hz) (bigonPoly_neg_one_bigonMap_ne_zero _) ?_
    have h1 := hφτ z hz
    simp only [hφ, hN, hD] at h1
    rw [h1]
    exact (bigonPoly_div_bigonMap _).symm
  have hg1 : AnalyticOnNhd ℂ (fun z => f z - B z) (ball 0 1) :=
    (hd.sub hBd).analyticOnNhd isOpen_ball
  have hg2 : AnalyticOnNhd ℂ (fun z => 1 - f z * B z) (ball 0 1) :=
    ((differentiableOn_const 1).sub (hd.mul hBd)).analyticOnNhd isOpen_ball
  have hmain : EqOn f B (ball 0 1) := by
    by_contra hcon
    obtain ⟨z₀, hz₀, hne⟩ : ∃ z₀ ∈ ball (0 : ℂ) 1, f z₀ - B z₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hcon fun z hz => sub_eq_zero.1 (h z hz)
    have hev : (fun z => 1 - f z * B z) =ᶠ[nhds z₀] 0 := by
      have hcont : ContinuousAt (fun z => f z - B z) z₀ := (hg1 z₀ hz₀).continuousAt
      filter_upwards [hcont.eventually_ne hne, isOpen_ball.mem_nhds hz₀] with z h1 h2
      exact (mul_eq_zero.1 (hdich z (ball_subset_closedBall h2))).resolve_left h1
    have hzero : EqOn (fun z => 1 - f z * B z) 0 (ball 0 1) :=
      hg2.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 1).isPreconnected hz₀ hev
    have hzero' : EqOn (fun z => 1 - f z * B z) 0 (closedBall 0 1) :=
      hzero.of_subset_closure (continuousOn_const.sub (hc.mul hBc)) continuousOn_const
        ball_subset_closedBall (by rw [hcl])
    -- the point sent to `1` by the translation, where the bigon map vanishes
    have h1mem : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have hz₁ := congrArg Subtype.val (diskTranslation_neg_comp hc1 ⟨1, h1mem⟩)
    rw [coe_diskTranslation] at hz₁
    have h := hzero' (diskTranslation (-c) (by rwa [abs_neg]) ⟨1, h1mem⟩).2
    simp only [hB, hz₁, bigonMap_one, mul_zero, sub_zero, Pi.zero_apply] at h
    exact one_ne_zero h
  exact ⟨c, hc1, hmain.of_subset_closure hc hBc ball_subset_closedBall (by rw [hcl])⟩

end ModelDisk

end HeegaardFloer
