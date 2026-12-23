/-
Reciprocals of q-Pochhammer symbols with integer subscripts.
-/
import Canon.Published2.QPochhammerInv
import Canon.Published3.Algebra.IntegerPochhammer
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Reciprocals of `q`-Pochhammer symbols with integer subscripts

## Main statement

* `Published3.qPochhammerInv_eq_inv`: the reciprocal symbol `1 / (x)_n` is the inverse of
  `(x; x)_n`, also for negative `n`.
-/

namespace Published3

open Published2 Finset

/-- The reciprocal symbol `1 / (x)_n` is the inverse of `(x; x)_n` for every integer `n`. For a
negative `n` both sides are `0`, since one of the factors of `(x; x)_n` has a pole there. -/
theorem qPochhammerInv_eq_inv {K : Type*} [Field K] {x : K} (hx : x ≠ 0) (n : ℤ) :
    qPochhammerInv x n = (qPochhammerInt x x n)⁻¹ := by
  cases n with
  | ofNat n =>
    refine (Ring.inverse_eq_inv _).trans (congrArg _ ?_)
    change ∏ i ∈ Icc 1 n, (1 - x ^ i) = ∏ j ∈ range n, (1 - x * x ^ j)
    simp_rw [← pow_succ', range_eq_Ico, prod_Ico_add' (fun i => 1 - x ^ i) 0 n 1]
    rfl
  | negSucc m =>
    change 0 = (∏ j ∈ range (m + 1), (1 - x * x ^ (-(m + 1 : ℤ)) * x ^ j))⁻¹⁻¹
    rw [inv_inv, eq_comm]
    refine prod_eq_zero (self_mem_range_succ m) ?_
    rw [← zpow_one_add₀ hx, ← zpow_natCast, ← zpow_add₀ hx]
    simp

end Published3
