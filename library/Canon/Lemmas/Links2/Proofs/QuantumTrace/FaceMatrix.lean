/-
The matrix of a single triangle.
-/
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.CornerMatrix
import Canon.Published2.SideLabelling.TriangleMatrix

/-!
# The skew adjacency matrix of a single triangle

For the calculation of quantum traces the proofs take a single triangle with three different sides
`0, 1, 2`.  Its matrix in the proofs is the transpose, and so the negative, of the official matrix
of the triangle.

* `Published2.Links.QuantumTrace.faceMatrix_eq_transpose`: the two matrices.
-/

namespace Published2.Links.QuantumTrace

/-- **The matrix of a triangle.** The matrix `Canon.QuantumTrace.faceMatrix` of the proofs is the
transpose of the official matrix of a triangle whose sides `0, 1, 2` are three different edges. -/
theorem faceMatrix_eq_transpose : Canon.QuantumTrace.faceMatrix =
    (SideLabelling.triangleMatrix (fun (_ : Unit) (k : Fin 3) => k) ()).transpose := by
  have h : Function.Injective fun k : Fin 3 => k := Function.injective_id
  rw [SideLabelling.triangleMatrix, if_pos h]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end Published2.Links.QuantumTrace
