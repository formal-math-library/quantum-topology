import Canon.Lemmas.JonesApproximation.QubitCode
import Canon.Published3.JonesApproximation.SparseEncoding

/-!
# The qubit code is the sparse encoding

The walk of a string of bits that the proofs use, and their encoding of the vectors on strings of
bits by vectors on walks, are the official ones.

## Main results

* `codeVertex_eq`, `codeWalk_eq`: the vertices of the walk and the walk.
* `codeVec_eq`: the encoding of vectors.
-/

open JonesApproximation

namespace Published3.Links.QubitCode

variable {r Q : ℕ} (h : 4 ≤ r)

/-- The **vertices** of the walk of a string of bits. -/
theorem codeVertex_eq (x : Fin Q → Bool) (j : Fin (4 * Q + 1)) :
    codeVertex x j = (PathModel.qubitWalk h x).1 j := by
  have := j.isLt
  simp only [codeVertex, PathModel.qubitWalk]
  split_ifs <;> first | rfl | omega

/-- The **walk** of a string of bits. -/
theorem codeWalk_eq (x : Fin Q → Bool) : codeWalk h x = PathModel.qubitWalk h x :=
  Subtype.ext (funext fun j => Fin.ext (codeVertex_eq h x j))

/-- The **encoding** of the vectors on strings of bits. -/
theorem codeVec_eq (v : (Fin Q → Bool) → ℂ) : codeVec h v = PathModel.qubitEncoding h Q v := by
  funext P
  rw [codeVec_eq_sum, PathModel.qubitEncoding, Fintype.linearCombination_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [codeWalk_eq, Pi.single_apply, eq_comm]

end Published3.Links.QubitCode
