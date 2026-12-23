import Canon.Lemmas.Links3.Proofs.KnotPolynomial.SparseRMatrix

/-!
# The inverse of Jimbo's R-matrix

The state sums of the HOMFLY polynomial use the matrix `slR'` at the negative crossings.  It is the
inverse of the matrix of Jimbo's R-matrix.

## Main result

* `Published3.Links.InverseRMatrix.inv_toMatrix_jimboRMatrix`
-/

open LinkPoly.MortonCromwell Published3.Links.SparseRMatrix

namespace Published3.Links.InverseRMatrix

/-- **The matrix at the negative crossings is the inverse of that of Jimbo's R-matrix**, in the
basis of the tensors `e_a ⊗ e_b`. -/
theorem inv_toMatrix_jimboRMatrix {K : Type*} [Field K] (q : Kˣ) (N : ℕ) :
    (LinearMap.toMatrix (pairBasis K N) (pairBasis K N) (QuantumGroup.jimboRMatrix q N))⁻¹ =
      slR' (q : K) := by
  rw [toMatrix_jimboRMatrix]
  exact Matrix.inv_eq_right_inv (slR_mul_slR' q N)

end Published3.Links.InverseRMatrix
