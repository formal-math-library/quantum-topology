import Canon.Lemmas.Hecke.Bead.LabelsSimple
import Canon.Lemmas.Links.Proofs.Hecke.WenzlRepresentation
import Canon.Lemmas.Links.Proofs.Young.AdmissibleTableau
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# The blocks of the path representation and the Jones–Wenzl representation

`HeckeAlgebraB.Bead.blockHom` maps the Hecke algebra at `q = exp (2 π i / (k + K))` to a product of
matrix algebras, one for each alcove diagram `μ` with `n` cells, `k` rows and level `K`; its
component at `μ` is the path representation on the bead paths to `μ`. This file shows that it is the
Jones–Wenzl representation `Published.Hecke.jonesWenzlRepresentation`, the direct sum of the
representations of all `(k, k + K)`-diagrams with `n` cells. The alcove diagrams are the
`(k, k + K)`-diagrams, the bead paths to a diagram are its admissible standard tableaux, and the
matrices agree after a change of the signs of the basis vectors.

## Main definitions

* `Published.Links.JonesWenzlRepresentation.blockEquiv`: the isomorphism of the two products of
  matrix algebras.

## Main results

* `Published.Links.JonesWenzlRepresentation.blockHom_eq`: it takes one representation to the other.
-/

namespace Published.Links.JonesWenzlRepresentation

open HeckeAlgebraB HeckeAlgebraB.Bead KazhdanWenzl Young Hecke
open WenzlRepresentation (sign sign_mul_self rep_path)

variable {k K n : ℕ}

/-- The diagonal matrix of the signs of the tableaux of one shape is its own adjoint. -/
theorem star_diagonal_sign (k r : ℕ) (μ : YoungDiagram) (n : ℕ) :
    star (Matrix.diagonal (sign (k := k) (r := r) (μ := μ) (n := n))) = Matrix.diagonal sign := by
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  exact congrArg _ (funext fun t => by simp [sign])

/-- The diagonal matrix of the signs of the tableaux of one shape is unitary. -/
noncomputable def signMatrix (k r : ℕ) (μ : YoungDiagram) (n : ℕ) :
    unitary (Matrix (AdmissibleTableau k r μ n) (AdmissibleTableau k r μ n) ℂ) :=
  ⟨Matrix.diagonal sign, by
    rw [Unitary.mem_iff, star_diagonal_sign, Matrix.diagonal_mul_diagonal, and_self,
      ← Matrix.diagonal_one]
    exact congrArg _ (funext sign_mul_self)⟩

/-- The alcove diagrams with `n` cells, `k` rows and level `K` are the `(k, k + K)`-diagrams with
`n` cells. -/
def labelEquiv (k K n : ℕ) :
    {μ : YoungDiagram // μ.IsWenzlDiagram k (k + K) ∧ μ.card = n} ≃ Alc k (k + K) n where
  toFun μ := Alc.ofIsAlcove ((BeadPath.isWenzlDiagram_iff.1 μ.2.1).mono
    (Nat.add_sub_cancel_left k K).ge) μ.2.2
  invFun μ := ⟨μ.1.1, BeadPath.isWenzlDiagram_iff.2 (isAlcove_label μ), μ.1.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [NeZero (k + K)]

/-- The isomorphism of the matrix algebras of a diagram: a change of the signs of the basis vectors,
followed by the bijection of the admissible standard tableaux with the bead paths. -/
noncomputable def matrixEquiv (hl : 3 ≤ k + K) (μ : Alc k (k + K) n) :
    Matrix (AdmissibleTableau k (k + K) μ.1.1 n) (AdmissibleTableau k (k + K) μ.1.1 n) ℂ ≃ₐ[ℂ]
      Matrix (Fin (Fintype.card (Fiber μ))) (Fin (Fintype.card (Fiber μ))) ℂ :=
  (Unitary.conjStarAlgAut ℂ _ (signMatrix k (k + K) μ.1.1 n)).toAlgEquiv.trans
    (Matrix.reindexAlgEquiv ℂ ℂ
      ((AdmissibleTableau.equiv (by omega) μ).trans (Fintype.equivFin (Fiber μ))))

/-- The entries of the image of a matrix under the isomorphism `matrixEquiv`. -/
theorem matrixEquiv_apply (hl : 3 ≤ k + K) (μ : Alc k (k + K) n)
    (M : Matrix (AdmissibleTableau k (k + K) μ.1.1 n) (AdmissibleTableau k (k + K) μ.1.1 n) ℂ)
    (s t : AdmissibleTableau k (k + K) μ.1.1 n) :
    matrixEquiv hl μ M (Fintype.equivFin _ (AdmissibleTableau.equiv (by omega) μ s))
      (Fintype.equivFin _ (AdmissibleTableau.equiv (by omega) μ t)) = sign s * sign t * M s t := by
  have h : matrixEquiv hl μ M (Fintype.equivFin _ (AdmissibleTableau.equiv (by omega) μ s))
      (Fintype.equivFin _ (AdmissibleTableau.equiv (by omega) μ t)) =
        (Matrix.diagonal sign * M * star (Matrix.diagonal sign) : Matrix _ _ ℂ) s t := by
    simp [matrixEquiv, signMatrix]
  rw [h, star_diagonal_sign, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm]

/-- The block of one diagram `μ` is the representation `Published.Hecke.wenzlRepresentation` of
`μ`. -/
theorem finRep_eq (hl : 3 ≤ k + K) (μ : Alc k (k + K) n)
    (x : HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) n) :
    finRep hl μ x =
      matrixEquiv hl μ (wenzlRepresentation k hl (Or.inl root_eq_exp) μ.1.1 n x) := by
  ext a b
  obtain ⟨p, rfl⟩ := (Fintype.equivFin (Fiber μ)).surjective a
  obtain ⟨q, rfl⟩ := (Fintype.equivFin (Fiber μ)).surjective b
  obtain ⟨s, rfl⟩ := (AdmissibleTableau.equiv (by omega) μ).surjective p
  obtain ⟨t, rfl⟩ := (AdmissibleTableau.equiv (by omega) μ).surjective q
  rw [finRep_apply, blockRep_apply, matrixEquiv_apply]
  exact rep_path hl x s t

/-- The isomorphism of the two products of matrix algebras, over the diagrams with `n` cells. On the
factor of a diagram it is `matrixEquiv`. -/
noncomputable def blockEquiv (hl : 3 ≤ k + K) (n : ℕ) :
    (∀ μ : {μ : YoungDiagram // μ.IsWenzlDiagram k (k + K) ∧ μ.card = n},
        Matrix (AdmissibleTableau k (k + K) μ.1 n) (AdmissibleTableau k (k + K) μ.1 n) ℂ) ≃ₐ[ℂ]
      ∀ μ : Alc k (k + K) n,
        Matrix (Fin (Fintype.card (Fiber μ))) (Fin (Fintype.card (Fiber μ))) ℂ :=
  (AlgEquiv.piCongrLeft' ℂ _ (labelEquiv k K n)).trans (AlgEquiv.piCongrRight (matrixEquiv hl))

/-- **The blocks of the path representation are the Jones–Wenzl representation.** The isomorphism
`blockEquiv` of the products of matrix algebras takes `Published.Hecke.jonesWenzlRepresentation` at
`q = exp (2 π i / (k + K))` to `HeckeAlgebraB.Bead.blockHom`. -/
theorem blockHom_eq (hl : 3 ≤ k + K) (n : ℕ) :
    blockHom hl n = (blockEquiv hl n).toAlgHom.comp
      (jonesWenzlRepresentation k hl (Or.inl root_eq_exp) n) :=
  AlgHom.ext fun x => funext fun μ => finRep_eq hl μ x

end Published.Links.JonesWenzlRepresentation
