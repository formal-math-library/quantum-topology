import Canon.Lemmas.Links2.SymmetricFunction.Omega
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.HookShift
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.TypeCuts

/-!
# The substitution of elementary functions for complete ones

The proofs define the elementary symmetric functions by a recursion. They are the official ones, and
the substitution of `e_k` for `h_k` is the official involution on the ring of symmetric functions
over the integers.

## Main results

* `Published2.Links.SymmetricFunction.elementary_eq`
* `Published2.Links.SymmetricFunction.elementaryHom_eq`
-/

open Finset SkeinStructure

namespace Published2.Links.SymmetricFunction

/-- The official elementary functions satisfy the recursion of the proofs. -/
theorem sum_complete_mul_elementary (n : ℕ) :
    ∑ i ∈ range (n + 1), (-1) ^ i * _root_.SymmetricFunction.complete ℤ (i : ℤ) *
      Published2.SymmetricFunction.elementary ℤ (n - i) = if n = 0 then 1 else 0 := by
  rw [← Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
    (-1) ^ i * _root_.SymmetricFunction.complete ℤ (i : ℤ) *
      Published2.SymmetricFunction.elementary ℤ j, ← Nat.sum_antidiagonal_swap]
  have h := congrArg ((-1) ^ n * ·)
    (Published2.SymmetricFunction.sum_elementary_mul_complete ℤ n)
  rw [mul_sum] at h
  refine (sum_congr rfl fun x hx => ?_).trans (h.trans ?_)
  · rw [← mem_antidiagonal.1 hx, pow_add, ← mul_assoc, ← mul_assoc, mul_right_comm _ _ ((-1) ^ x.1),
      ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring
  · split_ifs with hn
    · rw [hn, pow_zero, one_mul]
    · rw [mul_zero]

/-- **The elementary functions agree.** -/
theorem elementary_eq (k : ℕ) :
    PlaneCurve.elementary k = Published2.SymmetricFunction.elementary ℤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h := (PlaneCurve.sum_complete_mul_elementary k).trans (sum_complete_mul_elementary k).symm
    rw [sum_range_succ', sum_range_succ', sum_congr rfl fun i hi => by
      rw [ih _ (Nat.sub_lt_self i.succ_pos (mem_range.1 hi))]] at h
    simpa using h

/-- **The substitution is the official involution**: the substitution of elementary functions for
complete ones that the proofs use is the official involution on the symmetric functions over the
integers. -/
theorem elementaryHom_eq :
    PlaneCurve.elementaryHom = (Published2.SymmetricFunction.omega ℤ : _ →+* _) := by
  refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
  simp [PlaneCurve.elementaryHom, Published2.SymmetricFunction.omega, elementary_eq]

end Published2.Links.SymmetricFunction
