/-
The representation of degree two of the dihedral group of order six.
-/
import Canon.Lemmas.TensorCat.RepDihedral
import Canon.Published2.DihedralRep

/-!
# The representation of degree two of the dihedral group of order six

The proofs give the integer matrices of this representation in a table.  They are the matrices of
the official standard representation.

## Main results

* `Published2.Links.TensorCat.dihedralThreeMatrix_eq`
* `Published2.Links.TensorCat.dihedralThreeRep_eq`
-/

namespace Published2.Links.TensorCat

/-- Every element of the dihedral group of order six has the same integer matrix in the table of the
proofs as in the official standard representation. -/
theorem dihedralThreeMatrix_eq (g : DihedralGroup 3) :
    _root_.TensorCat.dihedralThreeMatrix g = Published2.DihedralRep.standardMatrix g := by
  revert g
  decide

/-- The complex representation of the proofs is the official standard representation over `ℂ`. -/
theorem dihedralThreeRep_eq :
    _root_.TensorCat.dihedralThreeRep = Published2.DihedralRep.standardRep ℂ :=
  MonoidHom.ext fun g =>
    congrArg (fun m => Matrix.toLin' ((Int.castRingHom ℂ).mapMatrix m)) (dihedralThreeMatrix_eq g)

end Published2.Links.TensorCat
