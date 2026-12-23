import Canon.Lemmas.QuantumGroup.FreeOrthogonal.HaarInstances
import Canon.Published.FreeOrthogonal.SUqParameter

/-!
# The parameter of `SU_q(2)` as a matrix and as an invertible matrix

The quantum group `SU_q(2)` is the free orthogonal quantum group of one matrix of size two. For
`q ≠ 0` this matrix is the same whether it is given as a matrix or as an element of the general
linear group; for `q = 0` it is not invertible.

## Main results

* `Published.Links.SUqParameter.suqMat_eq`: the matrices agree for `q ≠ 0`.
* `Published.Links.SUqParameter.isUnit_suqMat_iff`: the matrix is invertible exactly for `q ≠ 0`.
-/

namespace Published.Links.SUqParameter

open FreeOrth Published.FreeOrthogonal

variable {q : ℝ}

/-- For `q ≠ 0` the matrix `FreeOrth.suqMat q` is the matrix of the element
`Published.FreeOrthogonal.suqParameter q hq` of the general linear group. -/
theorem suqMat_eq (hq : q ≠ 0) : suqMat q = (suqParameter q hq : Matrix (Fin 2) (Fin 2) ℂ) := rfl

/-- The matrix `FreeOrth.suqMat q` is invertible exactly for `q ≠ 0`. -/
theorem isUnit_suqMat_iff : IsUnit (suqMat q) ↔ q ≠ 0 := by
  refine ⟨?_, isUnit_suqMat⟩
  rintro h rfl
  simp [Matrix.isUnit_iff_isUnit_det, suqMat] at h

end Published.Links.SUqParameter
