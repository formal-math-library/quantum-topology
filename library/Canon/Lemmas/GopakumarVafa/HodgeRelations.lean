/-
Mumford's relation in the top degrees, and the cube of `λ_(g-1)`.
-/
import Canon.Lemmas.GopakumarVafa.DiscSeries
import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# The cube of `λ_(g-1)` from the one-part amplitude

Let `c i` be classes with `c i = 0` above `g` and `∑ (-1)^a c a c (k - a) = 0` for `k > 0`.  Then
`c g ^ 2 = 0` and `c (g-1) ^ 2 = 2 c g c (g-2)`, so the part of degree `3 g - 3` of a product of
three of their weighted series, with weights of sum zero, is a multiple of
`c (g-1) ^ 3`.  Against the coefficient of `d ^ 3` of the framed disc series this gives the
number `|B_2g| |B_(2g-2)| / (2 g (2 g - 2)!)`.

* `GopakumarVafa.sq_eq_zero_of_relation`, `GopakumarVafa.sq_eq_two_mul_of_relation`.
* `GopakumarVafa.two_mul_sum_triple`: the triple product.
* `GopakumarVafa.coeff_one_of_eval_mul_sq`: the linear coefficient of the one-part integrals.
* `GopakumarVafa.cube_value`: the value on `c (g-1) ^ 3`.
-/

noncomputable section

namespace GopakumarVafa

open Finset
open scoped Nat

variable {A : Type*} [CommRing A] {c : ℕ → A} {g : ℕ}

/-- The top class squares to zero. -/
theorem sq_eq_zero_of_relation (hg : 0 < g)
    (hrel : ∀ k, 0 < k → ∑ a ∈ range (k + 1), (-1 : A) ^ a * c a * c (k - a) = 0)
    (hvan : ∀ i, g < i → c i = 0) : c g ^ 2 = 0 := by
  have h := hrel (2 * g) (by omega)
  rw [sum_eq_single g (fun a ha hne => ?_) (fun h => absurd (mem_range.2 (by omega)) h),
    show 2 * g - g = g by omega] at h
  · calc c g ^ 2 = (-1 : A) ^ g * ((-1 : A) ^ g * c g * c g) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, sq]
      _ = 0 := by rw [h, mul_zero]
  · rcases lt_or_gt_of_ne hne with h1 | h1
    · rw [hvan (2 * g - a) (by omega), mul_zero]
    · rw [hvan a h1, mul_zero, zero_mul]

/-- The square of the class below the top one. -/
theorem sq_eq_two_mul_of_relation (hg : 2 ≤ g)
    (hrel : ∀ k, 0 < k → ∑ a ∈ range (k + 1), (-1 : A) ^ a * c a * c (k - a) = 0)
    (hvan : ∀ i, g < i → c i = 0) : c (g - 1) ^ 2 = 2 * c g * c (g - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
  have h := hrel (2 * k + 2) (by omega)
  rw [← sum_subset (s₁ := {k, k + 1, k + 2}) (by intro x hx; simp at hx; simp; omega)
      fun a ha hne => ?_,
    sum_insert (by simp), sum_pair (by omega), show 2 * k + 2 - k = k + 2 by omega,
    show 2 * k + 2 - (k + 1) = k + 1 by omega, show 2 * k + 2 - (k + 2) = k by omega,
    pow_succ (-1 : A) (k + 1), pow_succ (-1 : A) k] at h
  · rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    have hs : (-1 : A) ^ k * (-1) ^ k = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination (-(-1 : A) ^ k) * h +
      (2 * c (k + 2) * c k - c (k + 1) ^ 2) * hs
  · simp only [mem_range] at ha
    simp only [mem_insert, mem_singleton, not_or] at hne
    rcases lt_or_ge a k with h1 | h1
    · rw [hvan (2 * k + 2 - a) (by omega), mul_zero]
    · rw [hvan a (by omega), mul_zero, zero_mul]

/-- **The triple product in degree `3 g - 3`.** -/
theorem two_mul_sum_triple (hg : 2 ≤ g)
    (hrel : ∀ k, 0 < k → ∑ a ∈ range (k + 1), (-1 : A) ^ a * c a * c (k - a) = 0)
    (hvan : ∀ i, g < i → c i = 0) {u v w : A} (hw : u + v + w = 0) :
    2 * ∑ i ∈ range 4, ∑ j ∈ range 4, ∑ k ∈ range 4,
        (if i + j + k = 3 then u ^ i * v ^ j * w ^ k * (c (g - i) * c (g - j) * c (g - k)) else 0) =
      -(u * v * w) * c (g - 1) ^ 3 := by
  have h0 := sq_eq_zero_of_relation (by omega) hrel hvan
  have h1 := sq_eq_two_mul_of_relation hg hrel hvan
  simp only [sum_range_succ, sum_range_zero, Nat.reduceEqDiff, if_true, if_false,
    zero_add, add_zero, pow_zero, pow_one, one_mul, mul_one, Nat.sub_zero]
  linear_combination (2 * c g * c (g - 1) * c (g - 2) * (u * v + v * w + u * w)) * hw +
    (2 * c (g - 3) * (u ^ 3 + v ^ 3 + w ^ 3)) * h0 + (3 * c (g - 1) * u * v * w) * h1

/-- The linear coefficient of a polynomial that is the normalised disc series at every length. -/
theorem coeff_one_of_eval_mul_sq {R : Type*} [Field R] [Algebra ℚ R] {τ : R} (hg : 2 ≤ g)
    {P : Polynomial R} (h : ∀ d : ℕ, 0 < d →
      P.eval (d : R) * (d : R) ^ 2 = (-1) ^ g * (discPoly τ (2 * g)).eval (d : R)) :
    P.coeff 1 = algebraMap ℚ R ((-1) ^ g *
      (bernoulli (2 * g) * bernoulli (2 * g - 2) / (4 * g * (2 * g - 2)! : ℚ))) *
        (τ + τ ^ 2) := by
  have : CharZero R := charZero_of_injective_ringHom (algebraMap ℚ R).injective
  have he : P * Polynomial.X ^ 2 = Polynomial.C ((-1) ^ g) * discPoly τ (2 * g) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
      (f := fun d : ℕ => ((d + 1 : ℕ) : R)) fun a b hab => ?_).mono ?_)
    · simpa using hab
    · rintro x ⟨d, rfl⟩
      simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
      exact h (d + 1) d.succ_pos
  have h3 := congrArg (fun q => Polynomial.coeff q 3) he
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow', coeff_three_discPoly τ hg] at h3
  rw [if_pos (by norm_num)] at h3
  rw [h3, map_mul, map_pow, map_neg, map_one]
  ring

/-- **The value on `c (g-1) ^ 3`.**  If the linear coefficient in `d` of the one-part amplitude at
framing `1` is the functional `L` at `p` times the triple product of weights `1, 1, -2` with the
sign `(-1) ^ (g + 1)`, then `L (p c_(g-1) ^ 3)` is `|B_2g| |B_(2g-2)| / (2 g (2 g - 2)!)`. -/
theorem cube_value [Algebra ℚ A] (hg : 2 ≤ g)
    (hrel : ∀ k, 0 < k → ∑ a ∈ range (k + 1), (-1 : A) ^ a * c a * c (k - a) = 0)
    (hvan : ∀ i, g < i → c i = 0) (L : A →ₗ[ℚ] ℚ) (p : A) {P : Polynomial ℚ}
    (hP : P.coeff 1 = (-1) ^ (g + 1) * L (p * ∑ i ∈ range 4, ∑ j ∈ range 4, ∑ k ∈ range 4,
      (if i + j + k = 3 then
        (1 : A) ^ i * 1 ^ j * (-2) ^ k * (c (g - i) * c (g - j) * c (g - k)) else 0)))
    (hd : ∀ d : ℕ, 0 < d →
      P.eval (d : ℚ) * (d : ℚ) ^ 2 = (-1) ^ g * (discPoly (1 : ℚ) (2 * g)).eval (d : ℚ)) :
    L (p * c (g - 1) ^ 3) =
      |bernoulli (2 * g)| * |bernoulli (2 * g - 2)| / (2 * g * (2 * g - 2)! : ℚ) := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
  have ht := two_mul_sum_triple hg hrel hvan (u := (1 : A)) (v := 1) (w := -2) (by norm_num)
  set T := ∑ i ∈ range 4, ∑ j ∈ range 4, ∑ m ∈ range 4,
      (if i + j + m = 3 then (1 : A) ^ i * 1 ^ j * (-2) ^ m *
        (c (k + 2 - i) * c (k + 2 - j) * c (k + 2 - m)) else 0)
  have hT : p * T = p * c (k + 2 - 1) ^ 3 := by
    have h2 : ((1 / 2 : ℚ) • (1 : A)) * 2 = 1 := by
      rw [smul_mul_assoc, one_mul, ← map_ofNat (algebraMap ℚ A) 2, Algebra.algebraMap_eq_smul_one,
        smul_smul]
      norm_num
    linear_combination (p * ((1 / 2 : ℚ) • (1 : A))) * ht +
      (p * c (k + 2 - 1) ^ 3 - p * T) * h2
  have hc := coeff_one_of_eval_mul_sq hg hd
  rw [hP, hT, Algebra.algebraMap_self, RingHom.id_apply] at hc
  have key : ∀ {n : ℕ}, n ≠ 0 → |bernoulli (2 * n)| = (-1 : ℚ) ^ (n + 1) * bernoulli (2 * n) :=
    fun {n} hn => by
    rw [← abs_of_nonneg (neg_one_pow_mul_bernoulli_nonneg hn), abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
  rw [key (n := k + 2) (by omega), show 2 * (k + 2) - 2 = 2 * (k + 1) by omega,
    key (n := k + 1) (by omega)]
  rw [show 2 * (k + 2) - 2 = 2 * (k + 1) by omega] at hc
  have hs : ((-1 : ℚ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  generalize L (p * c (k + 2 - 1) ^ 3) = l at hc ⊢
  have hsign : (-1 : ℚ) ^ (k + 2 + 1) * (bernoulli (2 * (k + 2))) * ((-1) ^ (k + 1 + 1) * bernoulli (2 * (k + 1))) =
      -(bernoulli (2 * (k + 2)) * bernoulli (2 * (k + 1))) := by
    linear_combination (-(bernoulli (2 * (k + 2)) * bernoulli (2 * (k + 1)))) * hs
  rw [hsign]
  refine mul_left_cancel₀ (pow_ne_zero k (neg_ne_zero.2 (one_ne_zero (α := ℚ)))) ?_
  linear_combination -hc

end GopakumarVafa
