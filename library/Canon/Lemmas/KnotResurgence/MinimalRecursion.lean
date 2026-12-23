/-
Minimal recursions are unique up to a common factor.
-/
import Canon.KnotResurgence.QDifference

/-!
# Minimal recursions

A recursion of least order is determined up to a common factor of its coefficients.

## Main result

* `QDifference.IsMinimalRecursion.mul_eq_mul`
-/

open LaurentPolynomial

namespace QDifference

/-- **Two minimal recursions are proportional.** -/
theorem IsMinimalRecursion.mul_eq_mul {r : ℕ} {J : ℕ → ℤ[T;T⁻¹]}
    {a b : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹]} (ha : IsMinimalRecursion J a)
    (hb : IsMinimalRecursion J b) (i j : Fin (r + 1)) : a i * b j = a j * b i := by
  have key {c : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹]} (hc : ∀ N : ℕ, 1 ≤ N → ∑ j : Fin (r + 1),
      coefficientAt (isUnit_T (4 : ℤ)).unit (isUnit_T (4 * (N : ℤ))).unit (c j) * J (N + j) = 0)
      (hl : c (Fin.last r) = 0) : c = 0 := by
    by_contra h
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    induction j using Fin.lastCases with
    | last => exact hj hl
    | cast j =>
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
      exact ha.2 s s.lt_succ_self (fun k => c k.castSucc) ⟨fun h0 => hj (congrFun h0 j),
        fun N hN => by simpa [Fin.sum_univ_castSucc (n := s + 1), hl, coefficientAt] using hc N hN⟩
  have h1 (i : Fin (r + 1)) : a (Fin.last r) * b i = a i * b (Fin.last r) := by
    refine sub_eq_zero.1 (congrFun (key (c := fun j => a (Fin.last r) * b j -
      a j * b (Fin.last r)) (fun N hN => ?_) (sub_self _)) i)
    have h2 := ha.1.2 N hN
    have h3 := hb.1.2 N hN
    simp only [coefficientAt, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib] at h2 h3 ⊢
    simp only [mul_assoc, mul_left_comm _ (eval₂ _ _ (b (Fin.last r))), ← Finset.mul_sum, h2, h3,
      mul_zero, sub_zero]
  have h2 : a (Fin.last r) ≠ 0 := fun h => ha.1.1 (key ha.1.2 h)
  have h3 : b (Fin.last r) ≠ 0 := fun h => hb.1.1 (key hb.1.2 h)
  refine mul_left_cancel₀ (mul_ne_zero h2 h3) ?_
  linear_combination (a i * b (Fin.last r)) * h1 j - (a j * b (Fin.last r)) * h1 i

end QDifference
