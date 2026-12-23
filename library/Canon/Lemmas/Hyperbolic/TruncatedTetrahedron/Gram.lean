/-
The Gram matrix of a truncated tetrahedron as a function of its six dihedral angles.
-/
import Canon.Geometry.Hyperbolic.TruncatedTetrahedron
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.LinearCombination

/-!
# The Gram matrix of six dihedral angles

For angles `α` in the order of `UpperHalfSpace.TruncatedTetrahedron.angles` the matrix
`UpperHalfSpace.TruncatedTetrahedron.gramMatrix α` has `1` on the diagonal and `-cos` of the angle
between the faces `i` and `j` at `(i, j)`.  If at each of the four vertices the absolute values of
the three angles have sum below `π`, its cofactors satisfy the inequalities of a hyperideal
tetrahedron, and the length of the edge opposite to the pair of vertices is the inverse hyperbolic
cosine of a normalised cofactor.
-/

noncomputable section

open Real Matrix

namespace UpperHalfSpace.TruncatedTetrahedron

/-- The position in the list of six angles of the edge cut out by the faces `i` and `j`. -/
def edgeIndex : Fin 4 → Fin 4 → Fin 6 := ![![0, 0, 1, 5], ![0, 0, 2, 4], ![1, 2, 0, 3], ![5, 4, 3, 0]]

/-- `edgeIndex` does not depend on the order of the two faces. -/
theorem edgeIndex_comm (i j : Fin 4) : edgeIndex i j = edgeIndex j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The Gram matrix of the unit normals of faces with the dihedral angles `α`. -/
def gramMatrix (α : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  .of fun i j => if i = j then 1 else -cos (α (edgeIndex i j))

/-- The two vertices at the ends of the edge `eₖ`: the indices of the two other faces. -/
def edgeEnds : Fin 6 → Fin 4 × Fin 4 :=
  ![(2, 3), (1, 3), (0, 3), (0, 1), (0, 2), (1, 2)]

/-- The length of the edge `eₖ` between its two truncations, from the angles. -/
def edgeLength (α : Fin 6 → ℝ) (k : Fin 6) : ℝ :=
  arcosh ((gramMatrix α).adjugate (edgeEnds k).1 (edgeEnds k).2 /
    √((gramMatrix α).adjugate (edgeEnds k).1 (edgeEnds k).1 *
      (gramMatrix α).adjugate (edgeEnds k).2 (edgeEnds k).2))

/-- The Gram matrix is symmetric. -/
theorem gramMatrix_isSymm (α : Fin 6 → ℝ) : (gramMatrix α).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    simp only [gramMatrix, of_apply, edgeIndex_comm j i, eq_comm]

/-- The angles of the truncated tetrahedron at its edges. -/
theorem angles_edgeIndex (T : TruncatedTetrahedron) {i j : Fin 4} (h : i < j) :
    T.angles (edgeIndex i j) = T.dihedralAngle i j := by
  revert h
  fin_cases i <;> fin_cases j <;> simp [angles, edgeIndex]

end UpperHalfSpace.TruncatedTetrahedron
