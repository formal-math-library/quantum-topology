/-
The signs of the steps from the straight strands to the turnbacks.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiAlgebra
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# From the straight strands to the turnbacks

A map from the straight strands to the turnbacks through the square is a sum over the pigment `e`
of the circle of weights `u e`, and so is the map back.  The squares of the trips there and back
are known, and the fourth powers of the weights there up to one number.  As all products of the
sums with dots are polynomials, the sums vanish below the top.

* `GlFoam.sq_eq_of_pow_four_eq`: fourth powers fix squares.
* `GlFoam.sum_mul_pow_eq_zero`: the sums vanish.
-/

namespace GlFoam

open MvPolynomial LinkPoly.FoamEvaluation

variable {σ : Type*}

/-- Minus one is no square of a rational function. -/
theorem sq_ne_neg_one (z : RatFun σ ℤ) : z ^ 2 ≠ -1 := fun h => by
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (show IsIntegral (MvPolynomial σ ℤ) z from
      ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C (1 : MvPolynomial σ ℤ) two_ne_zero,
        by simp [h]⟩)
  have e : p ^ 2 = -1 :=
    IsFractionRing.injective (MvPolynomial σ ℤ) (RatFun σ ℤ) (by simpa using h)
  have := congrArg constantCoeff e
  simp only [map_pow, map_neg, map_one] at this
  exact (sq_nonneg (constantCoeff p)).not_gt (this.trans_lt (by norm_num))

/-- Fourth powers fix squares. -/
theorem sq_eq_of_pow_four_eq {x y : RatFun σ ℤ} (h : x ^ 4 = y ^ 4) : x ^ 2 = y ^ 2 := by
  rcases eq_or_eq_neg_of_sq_eq_sq (x ^ 2) (y ^ 2) (by rw [← pow_mul, ← pow_mul]; exact h) with e | e
  · exact e
  · by_cases hy : y = 0
    · subst hy
      simpa using e
    · exact absurd (by rw [div_pow, e, neg_div, div_self (pow_ne_zero 2 hy)])
        (sq_ne_neg_one (x / y))

variable [DecidableEq σ]

/-- **The sums below the top vanish.** -/
theorem sum_mul_pow_eq_zero {S : Finset σ} {a : σ} (ha : a ∉ S) {u v : σ → RatFun σ ℤ}
    {c : RatFun σ ℤ}
    (huv : ∀ e ∈ S, (u e * v e * (∏ j ∈ S.erase e, diagonal ℤ e j) ^ 2) ^ 2 =
      (∏ j ∈ S, diagonal ℤ a j) ^ 2)
    (hu : ∀ e ∈ S, (u e * ∏ j ∈ S.erase e, diagonal ℤ e j) ^ 4 = c)
    (hp : ∀ i l, (∑ e ∈ S, u e * algebraMap _ (RatFun σ ℤ) (X e : MvPolynomial σ ℤ) ^ i) *
      (∑ e ∈ S, v e * algebraMap _ (RatFun σ ℤ) (X e : MvPolynomial σ ℤ) ^ l) ∈
        (algebraMap (MvPolynomial σ ℤ) (RatFun σ ℤ)).range)
    {k : ℕ} (hk : k + 1 < S.card) :
    ∑ e ∈ S, u e * algebraMap _ (RatFun σ ℤ) (X e : MvPolynomial σ ℤ) ^ k = 0 := by
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  set P := fun e => ∏ j ∈ S.erase e, diagonal ℤ e j with hP
  set D := ∏ j ∈ S, diagonal ℤ a j with hD
  have hP0 : ∀ e, P e ≠ 0 := fun e => Finset.prod_ne_zero_iff.2 fun j hj =>
    diagonal_ne_zero (R := ℤ) (Finset.mem_erase.1 hj).1.symm
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj =>
    diagonal_ne_zero (R := ℤ) fun h => ha (by subst h; exact hj)
  set A := u e₀ * P e₀ with hA
  set B := v e₀ * P e₀ with hB
  have hAB : (A * B) ^ 2 = D ^ 2 := by
    rw [← huv e₀ he₀]
    simp only [hA, hB, hP]
    ring
  have hAB0 : A * B ≠ 0 := fun e => by
    rw [e, zero_pow two_ne_zero] at hAB
    exact pow_ne_zero 2 hD0 hAB.symm
  obtain ⟨hA0, hB0⟩ := mul_ne_zero_iff.1 hAB0
  have hε : ∀ e ∈ S, (u e * P e / A) ^ 2 = 1 := fun e he => by
    rw [div_pow, sq_eq_of_pow_four_eq ((hu e he).trans (hu e₀ he₀).symm), ← hA,
      div_self (pow_ne_zero 2 hA0)]
  have hε' : ∀ e ∈ S, (v e * P e / B) ^ 2 = 1 := fun e he => by
    have h₁ : (u e * P e) ^ 2 = A ^ 2 :=
      sq_eq_of_pow_four_eq ((hu e he).trans (hu e₀ he₀).symm)
    have h₂ : (u e * P e) ^ 2 * (v e * P e) ^ 2 = A ^ 2 * B ^ 2 := by
      rw [← mul_pow A B, hAB, ← huv e he]
      ring
    rw [h₁] at h₂
    rw [div_pow, mul_left_cancel₀ (pow_ne_zero 2 hA0) h₂, div_self (pow_ne_zero 2 hB0)]
  have key : ∀ (w : σ → RatFun σ ℤ) (W : RatFun σ ℤ) (i : ℕ), W ≠ 0 →
      signedSum S (fun e => w e * P e / W) i * W =
        ∑ e ∈ S, w e * algebraMap _ (RatFun σ ℤ) (X e : MvPolynomial σ ℤ) ^ i := by
    intro w W i hW
    rw [signedSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    have := hP0 e
    simp only [hP] at this ⊢
    field_simp
  have h := signedSum_eq_zero hε hε' ha (fun i l _ _ _ => ?_) hk
  · rw [← key u A k hA0, h, zero_mul]
  · have e : D / (A * B) * (D / (A * B)) = 1 := by
      rw [← sq, div_pow, hAB, div_self (pow_ne_zero 2 hD0)]
    have hmem : D / (A * B) ∈ (algebraMap (MvPolynomial σ ℤ) (RatFun σ ℤ)).range := by
      rcases mul_self_eq_one_iff.1 e with e | e <;> rw [e]
      exacts [one_mem _, neg_mem (one_mem _)]
    convert mul_mem (hp i l) hmem using 1
    rw [← key u A i hA0, ← key v B l hB0, ← hD]
    field_simp

end GlFoam
