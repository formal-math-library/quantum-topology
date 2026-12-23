/-
The Gram matrix of the faces of a truncated tetrahedron.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Normals
import Canon.Published3.Hyperbolic.DihedralGram

/-!
# The Gram matrix of the faces of a truncated tetrahedron

* `Published3.Links.DihedralGram.normalGram_eq`: minus the pairings of the unit normals of the
  faces are the entries of the Gram matrix of the dihedral angles.
-/

namespace Published3.Links.DihedralGram

open UpperHalfSpace

/-- **The Gram matrix of the unit normals is that of the dihedral angles.** -/
theorem normalGram_eq (T : TruncatedTetrahedron) :
    TruncatedTetrahedron.normalGram T = dihedralGram T.angles := by
  ext i j
  refine (congrArg Neg.neg (T.minkowskiPairing_unitNormal i j)).trans ?_
  fin_cases i <;> fin_cases j <;>
    simp [dihedralGram, TruncatedTetrahedron.gramMatrix, TruncatedTetrahedron.edgeIndex]

end Published3.Links.DihedralGram
