import Canon.Lemmas.LieSuper.Kac.SpecialLinearDatum
import Canon.Published2.LieSuper.SpecialLinearCartan

/-!
# Coroots and Cartan matrices of the special linear Lie superalgebras

The proofs write the simple coroots of `sl(V)`, for an ordered homogeneous basis of `V`, by their
diagonals. They are the official coroots, with the official Cartan matrix.

## Main results

* `Published2.Links.LieSuper.diagonal_chainDiag_eq`: the simple coroots.
* `Published2.Links.LieSuper.chainMatrix_eq`: the Cartan matrices.
-/

namespace Published2.Links.LieSuper

open LieSuperalgebraB

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I] (ε : I → ZMod 2) {n : ℕ}
  (σ : Fin (n + 1) ≃ I)

/-- The diagonal matrices of the proofs are the official simple coroots, for every ordering of a
homogeneous basis. -/
theorem diagonal_chainDiag_eq (i : Fin n) :
    Matrix.diagonal (chainDiag (K := K) ε σ i) = Published2.LieSuper.slCoroot ε σ i := by
  rw [diagonal_chainDiag, ← superCommutator_single_single_same]
  rfl

/-- The matrix of the proofs is the official Cartan matrix, for every ordering of a homogeneous
basis. -/
theorem chainMatrix_eq : chainMatrix ε σ = Published2.LieSuper.slCartanMatrix K ε σ := by
  ext i j
  rw [Published2.LieSuper.slCartanMatrix, Matrix.of_apply, ← diagonal_chainDiag_eq,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, chainMatrix]

end Published2.Links.LieSuper
