/-
The monomials below a string, in the proofs and officially.
-/
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.Chain
import Canon.Published2.QCharacter.StringSum

/-!
# The monomials below a string

Below the highest monomial of a string of `k` points there are `k` more monomials, each got from the
one before by dividing by a monomial `A_{i,b}`.  The proofs number them from the lowest one, the
official sum from the highest one.

## Main results

* `Published2.Links.QuantumAffine.chainSum_eq_stringSum`: the sums agree.
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace Published2.Links.QuantumAffine

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ) (i : I)

/-- The products of the monomials `A_{i,b}` along a string agree. -/
theorem rootString_eq_aMonomial (a : ℂˣ) (t : ℕ) : rootString C q i a t =
    QCharacter.aMonomial C q (QCharacter.stringMonomial (qPow C q i) i t (a * qPow C q i)) := by
  simp [rootString, QCharacter.stringMonomial, QCharacter.aMonomial, mul_right_comm]

/-- **The sums of the monomials below a string agree**, for every Cartan datum, node `i`, number of
points `k` and first point `a`. -/
theorem chainSum_eq_stringSum (k : ℕ) (a : ℂˣ) :
    chainSum C q i k a = QCharacter.stringSum C q i k a := by
  have hs (m t : ℕ) (b : ℂˣ) : QCharacter.stringMonomial (qPow C q i) i (m + t) b =
      QCharacter.stringMonomial (qPow C q i) i m b +
        QCharacter.stringMonomial (qPow C q i) i t (b * qPow C q i ^ (2 * m)) := by
    simp only [QCharacter.stringMonomial, Finset.sum_range_add, mul_add, pow_add, mul_assoc]
  rw [QCharacter.stringSum, chainSum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun t ht => congrArg (AddMonoidAlgebra.single · 1) ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_range_succ_iff.1 ht)
  rw [show m + t + 1 - 1 - t = m by omega, Nat.add_sub_cancel, chainExponent,
    rootString_eq_aMonomial, rootString_eq_aMonomial, hs m t (a * _), map_add, mul_assoc a,
    ← pow_succ', sub_add, add_sub_cancel_left]
  rfl

end Published2.Links.QuantumAffine
