/-
A holomorphic map of the closed unit disk onto the upper half of the unit disk.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A holomorphic bigon

The upper half of the unit disk is a bigon between the real axis and the unit circle, with
corners `-1` and `1`.  The map

`z ↦ (√(z + i) - √(1 + i z)) / (√(z + i) + √(1 + i z))`,

with the principal square roots, sends the closed unit disk into this bigon: it is continuous on
the closed disk and complex differentiable inside, it sends `-i` to `-1` and `i` to `1`, the arc
of the unit circle of non-negative real part into the real axis, and the arc of non-positive real
part into the upper half of the unit circle.  It is the composite of `z ↦ (z + i) / (1 + i z)`,
which sends the disk to the upper half plane, the square root, and `w ↦ (w - 1) / (w + 1)`.

## Main definitions and results

* `HeegaardFloer.bigonMap`: the map; `HeegaardFloer.bigonDisk`: the same as a continuous map of
  the closed unit disk.
* `HeegaardFloer.continuousOn_bigonMap`, `HeegaardFloer.differentiableOn_bigonMap`: it is
  continuous on the closed unit disk and complex differentiable in the open disk.
* `HeegaardFloer.bigonMap_neg_I`, `HeegaardFloer.bigonMap_I`: its values at `-i` and `i`.
* `HeegaardFloer.im_bigonMap_of_re_nonneg`, `HeegaardFloer.norm_bigonMap_of_re_nonpos`,
  `HeegaardFloer.im_bigonMap_nonneg_of_re_nonpos`: its values on the two boundary arcs.
* `HeegaardFloer.injective_bigonMap`: it is injective.
-/

open Complex Metric

namespace HeegaardFloer

/-- The map `z ↦ (√(z + i) - √(1 + i z)) / (√(z + i) + √(1 + i z))`, with the principal square
roots, which sends the closed unit disk onto the upper half of the unit disk, `-i` to `-1` and
`i` to `1`. -/
noncomputable def bigonMap (z : ℂ) : ℂ :=
  ((z + I) ^ (2⁻¹ : ℂ) - (1 + I * z) ^ (2⁻¹ : ℂ)) /
    ((z + I) ^ (2⁻¹ : ℂ) + (1 + I * z) ^ (2⁻¹ : ℂ))

/-- The two square roots in the definition of `bigonMap` do not add up to zero. -/
theorem bigonMap_denom_ne_zero (z : ℂ) : (z + I) ^ (2⁻¹ : ℂ) + (1 + I * z) ^ (2⁻¹ : ℂ) ≠ 0 := by
  intro h
  have hp : (z + I) ^ (2⁻¹ : ℂ) = -(1 + I * z) ^ (2⁻¹ : ℂ) := eq_neg_of_add_eq_zero_left h
  have hsq : z + I = 1 + I * z := by
    rw [← cpow_ofNat_inv_pow (z + I) 2, hp, neg_sq, cpow_ofNat_inv_pow]
  have hz : z = 1 := by
    have h1 : (z - 1) * (1 - I) = 0 := by linear_combination hsq
    have h2 : (1 : ℂ) - I ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
    have h3 := (mul_eq_zero.1 h1).resolve_right h2
    exact sub_eq_zero.1 h3
  subst hz
  have h4 : ((1 : ℂ) + I) ^ (2⁻¹ : ℂ) = 0 := by
    have h5 : ((1 : ℂ) + I) ^ (2⁻¹ : ℂ) + (1 + I) ^ (2⁻¹ : ℂ) = 0 := by simpa using h
    have h6 : (2 : ℂ) * (1 + I) ^ (2⁻¹ : ℂ) = 0 := by linear_combination h5
    exact (mul_eq_zero.1 h6).resolve_left two_ne_zero
  have h7 : (1 : ℂ) + I = 0 := by
    rw [← cpow_ofNat_inv_pow (1 + I) 2, h4]
    simp
  have := congrArg Complex.re h7
  simp at this

/-- The map `bigonMap` sends `-i` to `-1`. -/
theorem bigonMap_neg_I : bigonMap (-I) = -1 := by
  have h2 : (2 : ℂ) ^ (2⁻¹ : ℂ) ≠ 0 := by
    intro h
    have := cpow_ofNat_inv_pow (2 : ℂ) 2
    rw [h] at this
    norm_num at this
  have hd : (1 : ℂ) + I * -I = 2 := by
    rw [mul_neg, I_mul_I]
    norm_num
  rw [bigonMap, neg_add_cancel, hd, zero_cpow (by norm_num), zero_sub, zero_add,
    neg_div, div_self h2]

/-- The map `bigonMap` sends `i` to `1`. -/
theorem bigonMap_I : bigonMap I = 1 := by
  have h2 : (I + I) ^ (2⁻¹ : ℂ) ≠ 0 := by
    intro h
    have := cpow_ofNat_inv_pow (I + I) 2
    rw [h] at this
    have h3 := congrArg Complex.im this
    norm_num at h3
  have hd : (1 : ℂ) + I * I = 0 := by
    rw [I_mul_I]
    norm_num
  rw [bigonMap, hd, zero_cpow (by norm_num), sub_zero, add_zero, div_self h2]

/-- The map `bigonMap` is injective. -/
theorem injective_bigonMap : Function.Injective bigonMap := by
  intro z z' h
  have hc : (z + I) ^ (2⁻¹ : ℂ) * (1 + I * z') ^ (2⁻¹ : ℂ) =
      (z' + I) ^ (2⁻¹ : ℂ) * (1 + I * z) ^ (2⁻¹ : ℂ) := by
    rw [bigonMap, bigonMap, div_eq_div_iff (bigonMap_denom_ne_zero z)
      (bigonMap_denom_ne_zero z')] at h
    linear_combination h / 2
  have hsq : (z + I) * (1 + I * z') = (z' + I) * (1 + I * z) := by
    have := congrArg (fun w : ℂ => w ^ 2) hc
    simpa only [mul_pow, cpow_ofNat_inv_pow] using this
  have h2 : (2 : ℂ) * (z - z') = 0 := by
    linear_combination hsq - (z' - z) * I_mul_I
  have h3 := (mul_eq_zero.1 h2).resolve_left two_ne_zero
  exact sub_eq_zero.1 h3

/-- The map `bigonMap` is continuous on the closed unit disk. -/
theorem continuousOn_bigonMap : ContinuousOn bigonMap (closedBall 0 1) := by
  intro z hz
  have hz1 : ‖z‖ ≤ 1 := by simpa using hz
  have him : |z.im| ≤ 1 := (abs_im_le_norm z).trans hz1
  have hre : |z.re| ≤ 1 := (abs_re_le_norm z).trans hz1
  have hn : ContinuousAt (fun w : ℂ => (w + I) ^ (2⁻¹ : ℂ)) z := by
    have h1 : ContinuousAt (fun x : ℂ => x ^ (2⁻¹ : ℂ)) (z + I) := by
      refine continuousAt_cpow_const_of_re_pos ?_ (by norm_num)
      by_cases h0 : (z + I).im = 0
      · left
        have h1 : z.im = -1 := by
          have : z.im + 1 = 0 := by simpa using h0
          linarith
        have h2 : z.re = 0 := by
          have h3 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
            have := sq_le_sq' (by linarith [norm_nonneg z]) hz1
            rw [Complex.sq_norm, Complex.normSq_apply] at this
            nlinarith
          rw [h1] at h3
          nlinarith
        simp [h2]
      · exact Or.inr h0
    exact ContinuousAt.comp (f := fun w : ℂ => w + I) h1 (by fun_prop)
  have hd : ContinuousAt (fun w : ℂ => (1 + I * w) ^ (2⁻¹ : ℂ)) z := by
    have h1 : ContinuousAt (fun x : ℂ => x ^ (2⁻¹ : ℂ)) (1 + I * z) := by
      refine continuousAt_cpow_const_of_re_pos (Or.inl ?_) (by norm_num)
      have : (1 + I * z).re = 1 - z.im := by simp [sub_eq_add_neg]
      rw [this]
      linarith [(abs_le.1 him).2]
    exact ContinuousAt.comp (f := fun w : ℂ => 1 + I * w) h1 (by fun_prop)
  exact ((hn.sub hd).div (hn.add hd) (bigonMap_denom_ne_zero z)).continuousWithinAt

/-- The map `bigonMap` is complex differentiable in the open unit disk. -/
theorem differentiableOn_bigonMap : DifferentiableOn ℂ bigonMap (ball 0 1) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have him : |z.im| < 1 := (abs_im_le_norm z).trans_lt hz1
  have hn : DifferentiableAt ℂ (fun w : ℂ => (w + I) ^ (2⁻¹ : ℂ)) z := by
    refine DifferentiableAt.cpow_const (by fun_prop) ?_
    rw [mem_slitPlane_iff]
    right
    have : (z + I).im = z.im + 1 := by simp
    rw [this]
    linarith [(abs_lt.1 him).1]
  have hd : DifferentiableAt ℂ (fun w : ℂ => (1 + I * w) ^ (2⁻¹ : ℂ)) z := by
    refine DifferentiableAt.cpow_const (by fun_prop) ?_
    rw [mem_slitPlane_iff]
    left
    have : (1 + I * z).re = 1 - z.im := by simp [sub_eq_add_neg]
    rw [this]
    linarith [(abs_lt.1 him).2]
  exact ((hn.sub hd).div (hn.add hd) (bigonMap_denom_ne_zero z)).differentiableWithinAt

/-- On the unit circle the product of `z + i` and the conjugate of `1 + i z` is twice the real
part of `z`. -/
theorem add_I_mul_conj_one_add_I_mul {z : ℂ} (hz : ‖z‖ = 1) :
    (z + I) * (starRingEnd ℂ) (1 + I * z) = ((2 * z.re : ℝ) : ℂ) := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  apply Complex.ext
  · simp
    ring
  · simp
    nlinarith

/-- The imaginary part and the squared norm of `bigonMap z` in terms of the two square roots
`p = √(z + i)` and `r = √(1 + i z)`: the numerator `(p - r) * conj (p + r)` has real part
`‖p‖ ^ 2 - ‖r‖ ^ 2` and imaginary part `2 * im (p * conj r)`. -/
theorem bigonMap_eq_div_normSq (z : ℂ) :
    bigonMap z = (((z + I) ^ (2⁻¹ : ℂ) - (1 + I * z) ^ (2⁻¹ : ℂ)) *
      (starRingEnd ℂ) ((z + I) ^ (2⁻¹ : ℂ) + (1 + I * z) ^ (2⁻¹ : ℂ))) /
        (Complex.normSq ((z + I) ^ (2⁻¹ : ℂ) + (1 + I * z) ^ (2⁻¹ : ℂ)) : ℝ) := by
  have h := bigonMap_denom_ne_zero z
  rw [bigonMap, ← Complex.mul_conj, mul_div_mul_right _ _ ((map_ne_zero _).2 h)]

/-- A complex number whose square is a non-negative real number is real. -/
theorem im_eq_zero_of_sq_eq_ofReal {w : ℂ} {c : ℝ} (hc : 0 ≤ c) (h : w ^ 2 = (c : ℂ)) :
    w.im = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [sq] at h1 h2
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h1 h2
  by_contra hne
  have h3 : w.re = 0 := by
    have : w.re * w.im = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hne
  rw [h3] at h1
  have : 0 < w.im * w.im := mul_self_pos.2 hne
  linarith

/-- A complex number whose square is a non-positive real number is purely imaginary. -/
theorem re_eq_zero_of_sq_eq_ofReal {w : ℂ} {c : ℝ} (hc : c ≤ 0) (h : w ^ 2 = (c : ℂ)) :
    w.re = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [sq] at h1 h2
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h1 h2
  by_contra hne
  have h3 : w.im = 0 := by
    have : w.re * w.im = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hne
  rw [h3] at h1
  have : 0 < w.re * w.re := mul_self_pos.2 hne
  linarith

/-- On the unit circle the square of `√(z + i) * conj √(1 + i z)` is twice the real part of
`z`. -/
theorem sqrt_mul_conj_sqrt_sq {z : ℂ} (hz : ‖z‖ = 1) :
    ((z + I) ^ (2⁻¹ : ℂ) * (starRingEnd ℂ) ((1 + I * z) ^ (2⁻¹ : ℂ))) ^ 2 =
      ((2 * z.re : ℝ) : ℂ) := by
  rw [mul_pow, ← map_pow, cpow_ofNat_inv_pow, cpow_ofNat_inv_pow, add_I_mul_conj_one_add_I_mul hz]

/-- The map `bigonMap` sends the arc of the unit circle of non-negative real part into the real
axis. -/
theorem im_bigonMap_of_re_nonneg {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 ≤ z.re) :
    (bigonMap z).im = 0 := by
  have h0 := im_eq_zero_of_sq_eq_ofReal (by positivity) (sqrt_mul_conj_sqrt_sq hz)
  rw [bigonMap_eq_div_normSq, Complex.div_ofReal_im]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, map_add, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im] at h0 ⊢
  have : ((z + I) ^ (2⁻¹ : ℂ)).im * ((1 + I * z) ^ (2⁻¹ : ℂ)).re -
      ((z + I) ^ (2⁻¹ : ℂ)).re * ((1 + I * z) ^ (2⁻¹ : ℂ)).im = 0 := by linarith
  rw [div_eq_zero_iff]
  left
  linear_combination 2 * this

/-- The map `bigonMap` sends the arc of the unit circle of non-positive real part into the unit
circle. -/
theorem norm_bigonMap_of_re_nonpos {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re ≤ 0) :
    ‖bigonMap z‖ = 1 := by
  have h0 := re_eq_zero_of_sq_eq_ofReal (by linarith) (sqrt_mul_conj_sqrt_sq hz)
  have hne := bigonMap_denom_ne_zero z
  rw [bigonMap, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hne)]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im] at h0 ⊢
  linear_combination (-4 : ℝ) * h0

/-- The map `bigonMap` sends the arc of the unit circle of non-positive real part into the
closed upper half plane. -/
theorem im_bigonMap_nonneg_of_re_nonpos {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re ≤ 0) :
    0 ≤ (bigonMap z).im := by
  have him : |z.im| ≤ 1 := (abs_im_le_norm z).trans hz.le
  have hp_re : 0 ≤ ((z + I) ^ (2⁻¹ : ℂ)).re := by
    rw [cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  have hp_im : 0 ≤ ((z + I) ^ (2⁻¹ : ℂ)).im := by
    rw [cpow_inv_two_im_eq_sqrt]
    · exact Real.sqrt_nonneg _
    · have : (z + I).im = z.im + 1 := by simp
      rw [this]
      linarith [(abs_le.1 him).1]
  have hr_re : 0 ≤ ((1 + I * z) ^ (2⁻¹ : ℂ)).re := by
    rw [cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  have hr_im : ((1 + I * z) ^ (2⁻¹ : ℂ)).im ≤ 0 := by
    have hd : (1 + I * z).im = z.re := by simp
    rcases hre.lt_or_eq with h | h
    · rw [cpow_inv_two_im_eq_neg_sqrt (by rw [hd]; exact h)]
      exact neg_nonpos.2 (Real.sqrt_nonneg _)
    · rw [cpow_inv_two_im_eq_sqrt (by rw [hd, h])]
      have h1 : (1 + I * z).re = 1 - z.im := by simp [sub_eq_add_neg]
      have h2 : ‖1 + I * z‖ = 1 - z.im := by
        have h3 : 1 + I * z = ((1 - z.im : ℝ) : ℂ) := by
          apply Complex.ext
          · simp [sub_eq_add_neg]
          · simp [h]
        rw [h3, Complex.norm_real, Real.norm_of_nonneg]
        linarith [(abs_le.1 him).2]
      rw [h1, h2, sub_self, zero_div, Real.sqrt_zero]
  rw [bigonMap_eq_div_normSq, Complex.div_ofReal_im]
  refine div_nonneg ?_ (Complex.normSq_nonneg _)
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, map_add, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im]
  nlinarith [mul_nonneg hp_im hr_re, mul_nonneg hp_re (neg_nonneg.2 hr_im)]

/-- The map `bigonMap` as a continuous map of the closed unit disk into the plane. -/
noncomputable def bigonDisk : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun z => bigonMap z, continuousOn_iff_continuous_domRestrict.1 continuousOn_bigonMap⟩

theorem bigonDisk_apply (z : closedBall (0 : ℂ) 1) : bigonDisk z = bigonMap z := rfl

/-- The map `bigonDisk` is injective. -/
theorem injective_bigonDisk : Function.Injective bigonDisk :=
  fun _ _ h => Subtype.ext (injective_bigonMap h)

end HeegaardFloer
