/-
The R-matrix and the ribbon element of the group algebra of the group of order three over `ℤ/7`.
-/
import Canon.Bridge.Proofs.Hopf.Ribbon
import Canon.Other.Proofs.Lemmas.HopfAlgebra.CyclicThree.Basic
import Canon.Published3.Hopf.CyclicRMatrix
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# A group algebra with an R-matrix

The example of a quasitriangular group algebra, that of the group of order three over `ℤ/7`, has the
R-matrix of the character `a ↦ 4 ^ a`, and its ribbon element is the Drinfeld element.

## Main results

* `Published3.Links.CyclicThree.rMatrix_eq`: the R-matrix.
* `Published3.Links.CyclicThree.ribbon_eq`: the ribbon element.
-/

namespace Published3.Links.CyclicThree

/-- The number `4` is a third root of unity modulo `7`. -/
theorem four_pow_three : (4 : ZMod 7) ^ 3 = 1 := by
  decide

/-- The inverse of `3` modulo `7` is `5`. -/
theorem three_mul_five : ((3 : ℕ) : ZMod 7) * 5 = 1 := by
  decide

variable [Fact (Nat.Prime 7)]

/-- The R-matrix is the one of the character `a ↦ 4 ^ a` of `ℤ/3` with values in `ℤ/7`. -/
theorem rMatrix_eq :
    Canon.CyclicThree.rMatrix = Published3.cyclicRMatrix
      (AddChar.zmodChar 3 four_pow_three) := by
  rw [Published3.cyclicRMatrix, HandleCalculus.cyclicRMatrix, Finset.smul_sum,
    Canon.CyclicThree.rMatrix]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Canon.CyclicThree.idem, TensorProduct.tmul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [TensorProduct.tmul_smul, smul_smul, AddChar.zmodChar_apply,
    inv_eq_of_mul_eq_one_right three_mul_five]
  rfl

/-- The ribbon element is the Drinfeld element of the R-matrix. -/
theorem ribbon_eq :
    Canon.CyclicThree.ribbon = Hopf.drinfeldElement (ZMod 7) (Published3.cyclicRMatrix
      (AddChar.zmodChar 3 four_pow_three)) := by
  rw [← rMatrix_eq, Hopf.drinfeldElement_eq_other]
  exact Canon.CyclicThree.drinfeldElement_rMatrix.symm

end Published3.Links.CyclicThree
