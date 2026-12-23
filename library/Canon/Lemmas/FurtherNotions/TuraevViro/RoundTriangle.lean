/-
The regular triangle rounded to the unit disc.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The triangle with smooth interior in the disc

The map `z ↦ z / √(1 - 2|z|² + 2 Re z³)` carries the triangle with the corners `1, ω, ω²` onto the
closed unit disc, along the rays from the centre.  It is injective there, carries the boundary of
the triangle to the unit circle, fixes the corners and, inside, multiplies areas by a positive
factor.

## Main definitions

* `FurtherNotions.RoundTriangle.point`: the point with given barycentric coordinates.
* `FurtherNotions.RoundTriangle.round`: the map.

## Main results

* `FurtherNotions.RoundTriangle.eq_of_round_eq`, `exists_round_eq`: it is a bijection.
* `FurtherNotions.RoundTriangle.im_conj_fderiv_round`: the factor of the areas.
-/

open Set Complex
open scoped ComplexConjugate

noncomputable section

namespace FurtherNotions.RoundTriangle

/-- The corners `1, ω, ω²` of the regular triangle in the unit circle, anticlockwise. -/
def corner : Fin 3 → ℂ :=
  ![1, ⟨-1 / 2, √3 / 2⟩, ⟨-1 / 2, -(√3 / 2)⟩]

/-- The point of the plane with the barycentric coordinates `x`. -/
def point (x : Fin 3 → ℝ) : ℂ :=
  ∑ i, x i • corner i

/-- The real part of a point of the triangle. -/
theorem point_re (x : Fin 3 → ℝ) : (point x).re = x 0 - (x 1 + x 2) / 2 := by
  simp [point, corner, Fin.sum_univ_three]
  ring

/-- The imaginary part of a point of the triangle. -/
theorem point_im (x : Fin 3 → ℝ) : (point x).im = √3 / 2 * (x 1 - x 2) := by
  simp [point, corner, Fin.sum_univ_three]
  ring

/-- The square of the factor by which a point of the triangle is pushed outwards, inverted. -/
def weight (z : ℂ) : ℝ :=
  1 - 2 * normSq z + 2 * (z ^ 3).re

/-- The map that rounds the triangle to the unit disc along the rays from its centre. -/
def round (z : ℂ) : ℂ :=
  (√(weight z))⁻¹ • z

/-- The weight in real coordinates. -/
theorem weight_eq (z : ℂ) : weight z = 1 - 2 * (z.re ^ 2 + z.im ^ 2) +
    2 * (z.re ^ 3 - 3 * z.re * z.im ^ 2) := by
  have h : (z ^ 3).re = z.re ^ 3 - 3 * z.re * z.im ^ 2 := by
    rw [pow_succ, pow_two]
    simp
    ring
  rw [weight, h, normSq_apply]
  ring

/-- The distance from the centre in barycentric coordinates. -/
theorem normSq_point {x : Fin 3 → ℝ} (hx : ∑ i, x i = 1) :
    normSq (point x) = 1 - 3 * (x 0 * x 1 + x 1 * x 2 + x 2 * x 0) := by
  rw [Fin.sum_univ_three] at hx
  have h0 : x 0 = 1 - x 1 - x 2 := by linarith
  rw [normSq_apply, point_re, point_im, h0]
  linear_combination ((x 1 - x 2) ^ 2 / 4) * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

/-- The weight exceeds the squared distance by the product of the coordinates. -/
theorem weight_point {x : Fin 3 → ℝ} (hx : ∑ i, x i = 1) :
    weight (point x) = normSq (point x) + 27 * (x 0 * x 1 * x 2) := by
  rw [normSq_apply, weight_eq, point_re, point_im]
  rw [Fin.sum_univ_three] at hx
  have h0 : x 0 = 1 - x 1 - x 2 := by linarith
  rw [h0]
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  linear_combination (-(3 * (x 1 - x 2) ^ 2 / 4) -
    6 * ((1 - x 1 - x 2 - (x 1 + x 2) / 2) * ((x 1 - x 2) ^ 2 / 4))) * h3

variable {x y : Fin 3 → ℝ}

/-- The weight is positive on the triangle. -/
theorem weight_point_pos (hx : x ∈ stdSimplex ℝ (Fin 3)) : 0 < weight (point x) := by
  have h0 := hx.1 0
  have h1 := hx.1 1
  have h2 := hx.1 2
  have hs := hx.2
  rw [weight_point hx.2]
  refine lt_of_le_of_ne (add_nonneg (normSq_nonneg _) (by positivity)) fun h => ?_
  have hn : normSq (point x) = 0 := le_antisymm (by
    have : 0 ≤ 27 * (x 0 * x 1 * x 2) := by positivity
    linarith) (normSq_nonneg _)
  have hz := normSq_eq_zero.1 hn
  have hre := congrArg re hz
  have him := congrArg im hz
  rw [point_re, zero_re] at hre
  rw [point_im, zero_im] at him
  have h12 : x 1 = x 2 := by
    have := (mul_eq_zero.1 him).resolve_left (by positivity)
    linarith
  rw [Fin.sum_univ_three] at hs
  have e2 : x 2 = 1 / 3 := by linarith
  have e1 : x 1 = 1 / 3 := by linarith
  have e0 : x 0 = 1 / 3 := by linarith
  rw [hn, e0, e1, e2] at h
  norm_num at h

/-- The squared distance of the image from the centre. -/
theorem normSq_round (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    normSq (round (point x)) = normSq (point x) / weight (point x) := by
  have h := weight_point_pos hx
  rw [round, normSq_apply, smul_re, smul_im, smul_eq_mul, smul_eq_mul, normSq_apply]
  have h2 : (√(weight (point x)))⁻¹ * (√(weight (point x)))⁻¹ = (weight (point x))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h.le]
  rw [div_eq_mul_inv, ← h2]
  ring

/-- The triangle goes to the unit disc. -/
theorem norm_round_le (hx : x ∈ stdSimplex ℝ (Fin 3)) : ‖round (point x)‖ ≤ 1 := by
  have h := weight_point_pos hx
  have h0 := hx.1 0
  have h1 := hx.1 1
  have h2 := hx.1 2
  rw [← sq_le_one_iff₀ (norm_nonneg _), ← normSq_eq_norm_sq, normSq_round hx, div_le_one h,
    weight_point hx.2]
  exact le_add_of_nonneg_right (by positivity)

/-- Barycentric coordinates are determined by the point. -/
theorem eq_of_point_eq (hx : ∑ i, x i = 1) (hy : ∑ i, y i = 1) (h : point x = point y) : x = y := by
  have hre := congrArg re h
  have him := congrArg im h
  rw [point_re, point_re] at hre
  rw [point_im, point_im] at him
  have h3 : √3 / 2 ≠ 0 := by positivity
  have h12 := mul_left_cancel₀ h3 him
  rw [Fin.sum_univ_three] at hx hy
  have e0 : x 0 = y 0 := by linarith
  have e1 : x 1 = y 1 := by linarith
  have e2 : x 2 = y 2 := by linarith
  ext i
  fin_cases i <;> assumption

/-- Towards the centre the product of the coordinates grows. -/
theorem sq_mul_prod_lt (hx : x ∈ stdSimplex ℝ (Fin 3)) {c : ℝ} (h0 : 0 < c) (h1 : c < 1)
    (hy : ∀ i, y i = c * x i + (1 - c) / 3) : c ^ 2 * (x 0 * x 1 * x 2) < y 0 * y 1 * y 2 := by
  have hlt : ∀ i, c * x i < y i := fun i => by rw [hy i]; linarith
  have hnn : ∀ i, 0 ≤ c * x i := fun i => mul_nonneg h0.le (hx.1 i)
  have hpos : ∀ i, 0 < y i := fun i => (hnn i).trans_lt (hlt i)
  have key : ∀ i j k, x i ≤ 1 / 3 → x i * (c * x j) * (c * x k) < y i * y j * y k := by
    intro i j k hi
    have hle : x i ≤ y i := by
      rw [hy i]
      nlinarith
    refine mul_lt_mul'' (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (hnn j))
      (mul_lt_mul_of_pos_left (hlt j) (hpos i))) (hlt k)
      (mul_nonneg (hx.1 i) (hnn j)) (hnn k)
  have hs := hx.2
  rw [Fin.sum_univ_three] at hs
  rcases le_or_gt (x 0) (1 / 3) with h | h
  · linarith [key 0 1 2 h]
  · rcases le_or_gt (x 1) (1 / 3) with h' | h'
    · linarith [key 1 0 2 h']
    · linarith [key 2 0 1 (by linarith)]

/-- The rounding is injective on the triangle. -/
theorem eq_of_round_eq (hx : x ∈ stdSimplex ℝ (Fin 3)) (hy : y ∈ stdSimplex ℝ (Fin 3))
    (h : round (point x) = round (point y)) : x = y := by
  have key : ∀ {x y : Fin 3 → ℝ}, x ∈ stdSimplex ℝ (Fin 3) → y ∈ stdSimplex ℝ (Fin 3) →
      round (point x) = round (point y) → weight (point y) < weight (point x) → False := by
    intro x y hx hy h hlt
    have hwx := Real.sqrt_pos.2 (weight_point_pos hx)
    have hwy := Real.sqrt_pos.2 (weight_point_pos hy)
    set c := √(weight (point y)) / √(weight (point x))
    have hc0 : 0 < c := div_pos hwy hwx
    have hc1 : c < 1 := (div_lt_one hwx).2 (Real.sqrt_lt_sqrt (weight_point_pos hy).le hlt)
    have hp : point y = c • point x := by
      have e := congrArg (fun z => √(weight (point y)) • z) h
      simp only [round, smul_smul, mul_inv_cancel₀ hwy.ne', one_smul] at e
      rw [← e]
      rfl
    have hy' : ∀ i, y i = c * x i + (1 - c) / 3 := by
      refine congrFun (eq_of_point_eq (y := fun i => c * x i + (1 - c) / 3) hy.2 ?_ ?_)
      · have := hx.2
        rw [Fin.sum_univ_three] at this ⊢
        linear_combination c * this
      · rw [hp]
        apply Complex.ext
        · rw [point_re, smul_re, point_re, smul_eq_mul]
          ring
        · rw [point_im, smul_im, point_im, smul_eq_mul]
          ring
    have hw : weight (point y) = c ^ 2 * weight (point x) := by
      rw [div_pow, Real.sq_sqrt (weight_point_pos hy).le, Real.sq_sqrt (weight_point_pos hx).le,
        div_mul_cancel₀ _ (weight_point_pos hx).ne']
    have hn : normSq (point y) = c ^ 2 * normSq (point x) := by
      rw [hp, normSq_apply, normSq_apply, smul_re, smul_im, smul_eq_mul, smul_eq_mul]
      ring
    rw [weight_point hx.2, weight_point hy.2, hn] at hw
    linarith [sq_mul_prod_lt hx hc0 hc1 hy']
  rcases lt_trichotomy (weight (point x)) (weight (point y)) with hlt | he | hlt
  · exact (key hy hx h.symm hlt).elim
  · refine eq_of_point_eq hx.2 hy.2 ?_
    have hw := (Real.sqrt_pos.2 (weight_point_pos hy)).ne'
    rw [round, round, he] at h
    exact smul_right_injective ℂ (inv_ne_zero hw) h
  · exact (key hx hy h hlt).elim

/-- The weight is a polynomial. -/
theorem contDiff_weight {n : WithTop ℕ∞} : ContDiff ℝ n weight := by
  have h : weight = fun z => 1 - 2 * (reCLM z ^ 2 + imCLM z ^ 2) +
      2 * (reCLM z ^ 3 - 3 * reCLM z * imCLM z ^ 2) := funext weight_eq
  rw [h]
  fun_prop

/-- Every point of the unit disc is the image of a point of the triangle. -/
theorem exists_round_eq {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ x ∈ stdSimplex ℝ (Fin 3), round (point x) = z := by
  let d : Fin 3 → ℝ := ![2 / 3 * z.re, -(z.re / 3) + √3 / 3 * z.im, -(z.re / 3) - √3 / 3 * z.im]
  let p : ℝ → Fin 3 → ℝ := fun t i => 1 / 3 + t * d i
  have hd : ∑ i, d i = 0 := by
    simp [d, Fin.sum_univ_three]
    ring
  have hp1 : ∀ t, ∑ i, p t i = 1 := fun t => by
    simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum, hd]
    norm_num
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hpt : ∀ t : ℝ, point (p t) = t • z := fun t => by
    apply Complex.ext
    · rw [point_re, smul_re, smul_eq_mul]
      simp [p, d]
      ring
    · rw [point_im, smul_im, smul_eq_mul]
      simp only [p, d, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
      linear_combination (t * z.im / 3) * h3
  obtain ⟨t₁, h₁, hmem, hle⟩ : ∃ t₁ : ℝ, 0 ≤ t₁ ∧ (∀ i, 0 ≤ p t₁ i) ∧
      weight (t₁ • z) ≤ t₁ ^ 2 := by
    by_cases h0 : z = 0
    · refine ⟨1, zero_le_one, fun i => ?_, ?_⟩
      · have : d i = 0 := by fin_cases i <;> simp [d, h0]
        simp [p, this]
      · simp [h0, weight]
    obtain ⟨i, hi⟩ := Finite.exists_min d
    have hneg : d i < 0 := by
      by_contra! hge
      have hall : ∀ j, d j = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hge.trans (hi j)).1 hd j (Finset.mem_univ j)
      refine h0 (Complex.ext ?_ ?_)
      · have := hall 0
        simpa [d] using this
      · have e0 := hall 0
        have e1 := hall 1
        simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
        have hre : z.re = 0 := by linarith
        rw [hre] at e1
        have : √3 / 3 ≠ 0 := by positivity
        simpa [this] using e1
    have ht : 0 < -(1 / 3) / d i := div_pos_of_neg_of_neg (by norm_num) hneg
    have hj : ∀ j, 0 ≤ p (-(1 / 3) / d i) j := fun j => by
      have h := mul_le_mul_of_nonneg_left (hi j) ht.le
      rw [div_mul_cancel₀ _ hneg.ne] at h
      simp only [p]
      linarith
    refine ⟨_, ht.le, hj, ?_⟩
    have hzero : p (-(1 / 3) / d i) i = 0 := by
      simp only [p]
      rw [div_mul_cancel₀ _ hneg.ne]
      norm_num
    have hprod : p (-(1 / 3) / d i) 0 * p (-(1 / 3) / d i) 1 * p (-(1 / 3) / d i) 2 = 0 := by
      rw [← Fin.prod_univ_three]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
    rw [← hpt, weight_point (hp1 _), hprod, hpt, normSq_eq_norm_sq, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, mul_zero, add_zero]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  have hc : Continuous fun t : ℝ => t ^ 2 - weight (t • z) :=
    (continuous_pow 2).sub ((contDiff_weight (n := 0)).continuous.comp
      (continuous_id.smul continuous_const))
  obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := intermediate_value_Icc h₁ hc.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by simp [weight], sub_nonneg.2 hle⟩)
  have hmem' : p t ∈ stdSimplex ℝ (Fin 3) := by
    refine ⟨fun i => ?_, hp1 t⟩
    rcases le_or_gt 0 (d i) with h | h
    · exact add_nonneg (by norm_num) (mul_nonneg ht0 h)
    · have := mul_le_mul_of_nonpos_right ht1 h.le
      have := hmem i
      simp only [p] at this ⊢
      linarith
  refine ⟨p t, hmem', ?_⟩
  have hw : weight (t • z) = t ^ 2 := (sub_eq_zero.1 ht).symm
  have hpos := weight_point_pos hmem'
  rw [hpt, hw] at hpos
  have ht' : t ≠ 0 := fun h => by simp [h] at hpos
  rw [hpt, round, hw, Real.sqrt_sq ht0, smul_smul, inv_mul_cancel₀ ht', one_smul]

/-- The rounding is smooth where the weight is positive. -/
theorem contDiffAt_round {n : WithTop ℕ∞} {z : ℂ} (hw : 0 < weight z) : ContDiffAt ℝ n round z :=
  ((contDiff_weight.contDiffAt.sqrt hw.ne').inv (Real.sqrt_pos.2 hw).ne').smul contDiffAt_id

/-- The radial derivative of the weight. -/
theorem fderiv_weight_self (z : ℂ) :
    fderiv ℝ weight z z = -4 * normSq z + 6 * (z ^ 3).re := by
  have h1 : HasDerivAt (fun t : ℝ => weight (t • z)) (fderiv ℝ weight ((1 : ℝ) • z) ((1 : ℝ) • z))
      1 := by
    have h := ((contDiff_weight (n := 1)).differentiable one_ne_zero ((1 : ℝ) • z)).hasFDerivAt
    exact h.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const z)
  have h2 : HasDerivAt (fun t : ℝ => weight (t • z)) (-4 * normSq z + 6 * (z ^ 3).re) 1 := by
    have h : (fun t : ℝ => weight (t • z)) =
        fun t => 1 - 2 * normSq z * t ^ 2 + 2 * (z ^ 3).re * t ^ 3 := funext fun t => by
      rw [weight, smul_pow, smul_re, smul_eq_mul, normSq_apply, smul_re, smul_im, smul_eq_mul,
        smul_eq_mul, normSq_apply]
      ring
    rw [h]
    have := (((hasDerivAt_pow 2 (1 : ℝ)).const_mul (2 * normSq z)).const_sub 1).add
      ((hasDerivAt_pow 3 (1 : ℝ)).const_mul (2 * (z ^ 3).re))
    refine this.congr_deriv ?_
    norm_num
    ring
  simpa using h1.unique h2

/-- The derivative of the rounding multiplies areas by a positive factor. -/
theorem im_conj_fderiv_round {z : ℂ} (hw : 0 < weight z) (p q : ℂ) :
    DifferentiableAt ℝ round z ∧
      (conj (fderiv ℝ round z p) * fderiv ℝ round z q).im =
        (1 - (z ^ 3).re) / weight z ^ 2 * (conj p * q).im := by
  have hd := ((contDiff_weight (n := 1)).differentiable one_ne_zero z).hasFDerivAt
  have hs := Real.sqrt_pos.2 hw
  have hg := (hasDerivAt_inv hs.ne').comp_hasFDerivAt z (hd.sqrt hw.ne')
  have hr := hg.fun_smul (hasFDerivAt_id z)
  refine ⟨hr.differentiableAt, ?_⟩
  have hf : fderiv ℝ round z = _ := hr.fderiv
  have hl : ∀ v, fderiv ℝ weight z v = v.re * fderiv ℝ weight z 1 + v.im * fderiv ℝ weight z I :=
    fun v => by
      conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • I by apply Complex.ext <;> simp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hz := fderiv_weight_self z
  rw [hl z] at hz
  have key : ∀ a b c d : ℝ, (conj (c • p + (d * (p.re * a + p.im * b)) • z) *
      (c • q + (d * (q.re * a + q.im * b)) • z)).im =
        c * (c + d * (z.re * a + z.im * b)) * (conj p * q).im := fun a b c d => by
    simp only [mul_im, conj_re, conj_im, add_re, add_im, smul_re, smul_im, smul_eq_mul]
    ring
  have h2 : √(weight z) ^ 2 = weight z := Real.sq_sqrt hw.le
  rw [hf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Function.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, hl p, hl q, ← mul_assoc]
  refine (key _ _ _ _).trans ?_
  rw [hz]
  congr 1
  field_simp
  have h4 : √(weight z) ^ 4 = weight z ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, h2]
  simp only [h2, h4]
  rw [weight]
  ring

end FurtherNotions.RoundTriangle
