import Canon.CategoryTheory.Monoidal.Fusion.RankFive
import Canon.Other.Proofs.Lemmas.Category.Modular.Datum.Tables
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# The fusion rules of `PSU(3)` at level four

The table `Canon.psuThreeFourFusion` numbers the five simple objects by their highest weights
`(0, 0)`, `(1, 1)`, `(3, 0)`, `(0, 3)`, `(2, 2)`. The official table `FusionTable.su3FourAdjoint`
takes them in the order `(0, 0)`, `(1, 1)`, `(2, 2)`, `(3, 0)`, `(0, 3)`. Otherwise the tables are
equal.
-/

namespace Published3.Links

/-- **Fusion rules of `PSU(3)` at level four.** The two tables differ by the numbering `2 ↦ 3`,
`3 ↦ 4`, `4 ↦ 2` of the simple objects. In the official table the matrix of the object `i` has the
multiplicity of `l` in the product of `i` and `j` in the row `l` and the column `j`. -/
theorem psuThreeFourFusion_eq (i j l : Fin 5) :
    Canon.psuThreeFourFusion i j l =
      FusionTable.su3FourAdjoint (c[2, 3, 4] i) (c[2, 3, 4] l) (c[2, 3, 4] j) := by
  revert i j l
  decide

end Published3.Links
