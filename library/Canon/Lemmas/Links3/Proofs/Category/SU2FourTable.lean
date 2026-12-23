import Canon.CategoryTheory.Monoidal.Fusion.RankFive
import Canon.Other.Proofs.Lemmas.Category.Modular.WeaklyIntegralTables

/-!
# Two tables of the fusion rules of `SU(2)₄`

`Canon.suTwoLevelFourFusion` lists the simple objects by their spins `0, 2, 1, 1/2, 3/2`, and the
official table `FusionTable.su2Four` by their labels `0, …, 4`, the doubled spins.  Up to this
change of order the two tables are equal.

## Main results

* `Published3.Links.SU2FourTable.suTwoLevelFourFusion_eq_su2Four`: the two tables agree.
-/

namespace Published3.Links.SU2FourTable

/-- The labels `0, 4, 2, 1, 3` of the simple objects of spins `0, 2, 1, 1/2, 3/2`. -/
def label : Equiv.Perm (Fin 5) where
  toFun := ![0, 4, 2, 1, 3]
  invFun := ![0, 3, 2, 4, 1]
  left_inv := by decide
  right_inv := by decide

/-- The multiplicity of the simple object `l` in the product of `i` and `j` is the same in both
tables. -/
theorem suTwoLevelFourFusion_eq_su2Four (i j l : Fin 5) :
    Canon.suTwoLevelFourFusion i j l = FusionTable.su2Four (label i) (label l) (label j) := by
  revert i j l
  decide

end Published3.Links.SU2FourTable
