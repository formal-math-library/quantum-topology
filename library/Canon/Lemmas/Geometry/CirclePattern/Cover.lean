/-
Three discs with right angles or one tangency cover the triangle of their centres.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Covering a triangle of centres

For three circles with pairwise products of centre distance `d² = r² + r'² + 2 k r r'`, the powers
of a convex combination of the centres, weighted by the coefficients, add up to minus a quadratic
form in the weighted radii. If all `k` are `0`, that form is positive definite, so an open disc
contains the point. If one `k` is `1`, it vanishes at one point only, where the two tangent
circles touch; the third circle passes through that point at right angles to both.

## Main results

* `CirclePattern.exists_dist_lt_of_orthogonal`: three orthogonal circles.
* `CirclePattern.exists_dist_lt_or_eq_touchPoint`: two tangent circles and one orthogonal to both.
* `CirclePattern.sub_div_eq_I_mul`: the directions at the touching point.
* `CirclePattern.exists_re_conj_mul_neg`: four such directions form a cusp.
-/

open Complex ComplexConjugate

noncomputable section

namespace CirclePattern

/-- The point where two externally tangent circles touch. -/
def touchPoint (p q : ℂ) (x y : ℝ) : ℂ := ((y / (x + y) : ℝ) : ℂ) * p + (x / (x + y) : ℝ) * q

/-- The squared distance from a point to a combination of three points with weights of sum one. -/
theorem normSq_combination_sub (p q s w : ℂ) {a b c : ℝ} (h : a + b + c = 1) :
    normSq (a * p + b * q + c * s - w) = a * normSq (p - w) + b * normSq (q - w) +
      c * normSq (s - w) -
      (a * b * normSq (p - q) + a * c * normSq (p - s) + b * c * normSq (q - s)) := by
  obtain rfl : c = 1 - a - b := by linarith
  simp only [normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
  ring

variable {p q s z : ℂ} {x y w : ℝ} {a b c : ℝ}

/-- The weighted powers of a combination of three centres. -/
theorem sum_weighted_power {k : ℝ} (h : a + b + c = 1) (hz : z = a * p + b * q + c * s)
    (hpq : normSq (p - q) = x ^ 2 + y ^ 2 + 2 * k * x * y) (hps : normSq (p - s) = x ^ 2 + w ^ 2)
    (hqs : normSq (q - s) = y ^ 2 + w ^ 2) :
    a * (normSq (z - p) - x ^ 2) + b * (normSq (z - q) - y ^ 2) + c * (normSq (z - s) - w ^ 2) =
      -((a * x) ^ 2 + (b * y) ^ 2 + (c * w) ^ 2 - 2 * k * (a * x) * (b * y)) := by
  have h1 := normSq_combination_sub p q s p h
  have h2 := normSq_combination_sub p q s q h
  have h3 := normSq_combination_sub p q s s h
  rw [← hz] at h1 h2 h3
  simp only [normSq_apply, sub_re, sub_im] at h1 h2 h3 hpq hps hqs ⊢
  obtain rfl : c = 1 - a - b := by linarith
  linear_combination a * h1 + b * h2 + (1 - a - b) * h3 + a * b * hpq +
    a * (1 - a - b) * hps + b * (1 - a - b) * hqs

/-- A point of the triangle of centres of three pairwise orthogonal circles lies in one of the
open discs. -/
theorem exists_dist_lt_of_orthogonal (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) (hz : z = a * p + b * q + c * s)
    (hpq : dist p q ^ 2 = x ^ 2 + y ^ 2) (hps : dist p s ^ 2 = x ^ 2 + w ^ 2)
    (hqs : dist q s ^ 2 = y ^ 2 + w ^ 2) :
    dist z p < x ∨ dist z q < y ∨ dist z s < w := by
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2, h3⟩ := hno
  simp only [Complex.dist_eq, ← normSq_eq_norm_sq] at hpq hps hqs
  have e := sum_weighted_power (k := 0) h hz (by simpa using hpq) hps hqs
  have g : ∀ (u : ℂ) (t : ℝ), 0 < t → t ≤ dist z u → 0 ≤ normSq (z - u) - t ^ 2 := fun u t ht hu => by
    rw [normSq_eq_norm_sq, ← Complex.dist_eq, sub_nonneg]
    exact pow_le_pow_left₀ ht.le hu 2
  have f1 := mul_nonneg ha (g p x hx h1)
  have f2 := mul_nonneg hb (g q y hy h2)
  have f3 := mul_nonneg hc (g s w hw h3)
  have k1 : (a * x) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (b * y), sq_nonneg (c * w)])
    (sq_nonneg _)
  have k2 : (b * y) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (a * x), sq_nonneg (c * w)])
    (sq_nonneg _)
  have k3 : (c * w) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (b * y), sq_nonneg (a * x)])
    (sq_nonneg _)
  simp [hx.ne', hy.ne', hw.ne'] at k1 k2 k3
  linarith

/-- A point of the triangle of centres of two tangent circles and a circle orthogonal to both lies
in one of the open discs or is the touching point, and then its weight at the third centre is
zero. -/
theorem exists_dist_lt_or_eq_touchPoint (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) (hz : z = a * p + b * q + c * s)
    (hpq : dist p q ^ 2 = (x + y) ^ 2) (hps : dist p s ^ 2 = x ^ 2 + w ^ 2)
    (hqs : dist q s ^ 2 = y ^ 2 + w ^ 2) :
    (dist z p < x ∨ dist z q < y ∨ dist z s < w) ∨ (c = 0 ∧ z = touchPoint p q x y) := by
  by_contra hno
  push Not at hno
  obtain ⟨⟨h1, h2, h3⟩, hne⟩ := hno
  simp only [Complex.dist_eq, ← normSq_eq_norm_sq] at hpq hps hqs
  have e := sum_weighted_power (k := 1) h hz (by rw [hpq]; ring) hps hqs
  have g : ∀ (u : ℂ) (t : ℝ), 0 < t → t ≤ dist z u → 0 ≤ normSq (z - u) - t ^ 2 := fun u t ht hu => by
    rw [normSq_eq_norm_sq, ← Complex.dist_eq, sub_nonneg]
    exact pow_le_pow_left₀ ht.le hu 2
  have f1 := mul_nonneg ha (g p x hx h1)
  have f2 := mul_nonneg hb (g q y hy h2)
  have f3 := mul_nonneg hc (g s w hw h3)
  have k1 : (a * x - b * y) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (c * w)]) (sq_nonneg _)
  have k2 : (c * w) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (a * x - b * y)]) (sq_nonneg _)
  rw [sq_eq_zero_iff, sub_eq_zero] at k1
  simp [hw.ne'] at k2
  subst k2
  have hxy : x + y ≠ 0 := by linarith
  refine hne rfl ?_
  have ea : a = y / (x + y) := by
    rw [eq_div_iff hxy]; linear_combination k1 + y * h
  have eb : b = x / (x + y) := by
    rw [eq_div_iff hxy]; linear_combination -k1 + x * h
  rw [hz, touchPoint, ← ea, ← eb]
  simp

/-- The directions from two tangent circles to their touching point are opposite units. -/
theorem sub_div_touchPoint (hx : 0 < x) (hy : 0 < y) (p q : ℂ) :
    (touchPoint p q x y - p) / x = (q - p) / ((x + y : ℝ) : ℂ) ∧
      (touchPoint p q x y - q) / y = -((q - p) / ((x + y : ℝ) : ℂ)) := by
  have hxy : (x : ℂ) + y ≠ 0 := by exact_mod_cast (by linarith : x + y ≠ 0)
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  constructor <;> simp only [touchPoint] <;> push_cast <;> field_simp <;> ring

/-- A circle orthogonal to two tangent circles and on their left passes through the touching point
with inward normal a quarter turn to the right. -/
theorem sub_div_eq_I_mul (hx : 0 < x) (hy : 0 < y) (hw : 0 < w)
    (hpq : dist p q ^ 2 = (x + y) ^ 2) (hps : dist p s ^ 2 = x ^ 2 + w ^ 2)
    (hqs : dist q s ^ 2 = y ^ 2 + w ^ 2)
    (hleft : 0 < (conj (q - p) * (s - p)).im) :
    (touchPoint p q x y - s) / w = -(I * ((q - p) / ((x + y : ℝ) : ℂ))) := by
  simp only [Complex.dist_eq, ← normSq_eq_norm_sq] at hpq hps hqs
  set u := q - p with hu
  set v := s - p with hv
  have hu2 : normSq u = (x + y) ^ 2 := by rw [hu, ← normSq_neg, neg_sub, hpq]
  have hv2 : normSq v = x ^ 2 + w ^ 2 := by rw [hv, ← normSq_neg, neg_sub, hps]
  have hvu : normSq (v - u) = y ^ 2 + w ^ 2 := by
    rw [hu, hv, sub_sub_sub_cancel_right, ← normSq_neg, neg_sub, hqs]
  have hre : (conj u * v).re = x * (x + y) := by
    simp only [normSq_apply, sub_re, sub_im, mul_re, conj_re, conj_im] at hu2 hv2 hvu ⊢
    linarith
  have hsq : (conj u * v).im ^ 2 = ((x + y) * w) ^ 2 := by
    have h := normSq_mul (conj u) v
    rw [normSq_conj, hu2, hv2, normSq_apply, hre] at h
    linear_combination h
  have him : (conj u * v).im = (x + y) * w :=
    (pow_left_inj₀ hleft.le (by positivity) two_ne_zero).1 hsq
  have hxy : ((x + y : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have hmul : conj u * v = ((x * (x + y) : ℝ) : ℂ) + ((x + y) * w : ℝ) * I :=
    Complex.ext (by simpa using hre) (by simpa using him)
  have hv' : v = ((x : ℂ) + w * I) / ((x + y : ℝ) : ℂ) * u := by
    have h1 : u * conj u = (((x + y) ^ 2 : ℝ) : ℂ) := by rw [mul_conj, hu2]
    have h2 : u * (conj u * v) = (((x + y) ^ 2 : ℝ) : ℂ) * v := by rw [← mul_assoc, h1]
    rw [hmul] at h2
    push_cast at h2 hxy ⊢
    field_simp
    apply mul_left_cancel₀ hxy
    linear_combination -h2
  have htouch : touchPoint p q x y - s = (x : ℂ) / ((x + y : ℝ) : ℂ) * u - v := by
    simp only [touchPoint, hu, hv]
    push_cast at hxy ⊢
    field_simp
    ring
  have hw' : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
  rw [htouch, hv']
  field_simp
  ring

/-- A nonzero vector has negative product with one of four directions at right angles. -/
theorem exists_re_conj_mul_neg {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (conj u * v).re < 0 ∨ (conj (-u) * v).re < 0 ∨ (conj (I * u) * v).re < 0 ∨
      (conj (-(I * u)) * v).re < 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2, h3, h4⟩ := hno
  simp only [map_neg, map_mul, conj_I, neg_mul, neg_re, neg_neg, mul_assoc, I_mul_re,
    neg_nonneg] at h1 h2 h3 h4
  refine mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 hu) hv (Complex.ext ?_ ?_)
  · simp only [zero_re]; linarith
  · simp only [zero_im]; linarith

end CirclePattern
