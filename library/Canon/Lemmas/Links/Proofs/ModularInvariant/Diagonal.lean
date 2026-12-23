import Canon.Lemmas.ModularInvariant.SlTwo.MatrixCandidates

/-!
# The diagonal modular invariant of affine `sl₂`

The proof of the classification of the modular invariants of affine `sl₂` treats the candidates as
functions of two natural numbers, the shifted labels. The diagonal candidate is the identity matrix,
which is the invariant of the `A`-series.

## Main results

* `Published.Links.DiagonalInvariant.of_candA`: on all natural numbers.
* `Published.Links.DiagonalInvariant.toMatrix_candA`: on the labels of a level.
-/

namespace Published.Links.DiagonalInvariant

open ModularInvariant.SlTwo

/-- **The diagonal candidate is the identity matrix.** The entries of the identity matrix
`Matrix.one` on the natural numbers are the values of `ModularInvariant.SlTwo.candA`. -/
theorem of_candA : Matrix.of candA = 1 :=
  Matrix.ext fun _ _ => rfl

/-- At every level `k` the values of `ModularInvariant.SlTwo.candA` at the shifted labels
`1, …, k + 1` form the identity matrix `Matrix.one` on the labels `0, …, k`. -/
theorem toMatrix_candA (k : ℕ) :
    Matrix.of (fun a b : Fin (k + 1) => (candA (a + 1) (b + 1) : ℂ)) = 1 :=
  ModularInvariant.SlTwo.toMatrix_candA k

end Published.Links.DiagonalInvariant
