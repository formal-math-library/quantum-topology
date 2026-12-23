/-
The weights below a weight of the Borel algebra, by official characters.
-/
import Canon.Lemmas.Links2.Proofs.QuantumAffine.RootShift

/-!
# Lowering a weight of the Borel algebra

The proofs on category `O` lower a weight `ω` of the Borel algebra of a quantum loop algebra by a
sum `β` of simple roots, `QuantumGroup.QuantumAffine.CategoryO.lowerWeight`.  This is the quotient
of `ω` by the official character of `β`, `QuantumGroup.QuantumAffine.Borel.weightCharacter`.

## Main results

* `Published2.Links.BorelWeight.lowerWeight_eq`: the lowered weights.
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace Published2.Links.BorelWeight

variable {I : Type} [Fintype I] (C : CartanDatum I) (q : ℂˣ)

/-- **Lowering a weight** by a sum of simple roots is division by its official character. -/
theorem lowerWeight_eq (ω : I → ℂˣ) (β : I → ℕ) : CategoryO.lowerWeight C q ω β =
    ω / Borel.weightCharacter C q (C.cartan.mulVec fun i => (β i : ℤ)) := by
  have h0 : CategoryO.rootShift C q 0 = 1 := by
    rw [rootShift_eq, Matrix.mulVec_zero]
    exact funext fun i => zpow_zero _
  rw [← rootShift_eq, CategoryO.lowerWeight, div_eq_mul_inv]
  refine congrArg (ω * ·) (eq_inv_of_mul_eq_one_left ?_)
  rw [← CategoryO.rootShift_add, neg_add_cancel, h0]

end Published2.Links.BorelWeight
