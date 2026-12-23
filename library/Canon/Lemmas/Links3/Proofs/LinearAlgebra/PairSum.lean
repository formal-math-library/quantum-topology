import Canon.Lemmas.Matrix.PairSum
import Canon.Published3.LinearAlgebra.Pfaffian

/-!
# The pair sum of a matrix and its Pfaffian

The proofs work with the signed sum over permutations of products of matrix entries at consecutive
pairs.  For a matrix of size `2 N` this is `2 ^ N * N!` times the Pfaffian.
-/

namespace Published3.Links

open Equiv

/-- **The pair sum** of a matrix of size `2 N` is `2 ^ N * N!` times the Pfaffian. -/
theorem pairSum_eq_smul_pfaffian {R : Type*} [CommRing R] [Algebra ℚ R] {N : ℕ}
    (A : Matrix (Fin (2 * N)) (Fin (2 * N)) R) :
    A.pairSum = (2 ^ N * N.factorial : ℚ) • pfaffian A := by
  rw [pfaffian, smul_inv_smul₀ (by positivity), Matrix.pairSum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  exact congrArg _ (Fintype.prod_equiv (finCongr (Nat.mul_div_cancel_left N two_pos)) _ _
    fun _ => rfl)

end Published3.Links
