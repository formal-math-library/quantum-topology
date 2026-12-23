import Canon.Knot.AlgebraicConcordanceGroup
import Canon.Lemmas.Checks.SeifertForm
import Canon.Lemmas.LinearAlgebra.IntSymplecticBasis
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.SpinWord

/-!
# Abstract Seifert forms and symplectic bases

`StableMappingClass.BirmanCraggs.IsSeifertForm` asks an integer matrix to have as skew part the
standard symplectic matrix.  The official abstract Seifert forms have any unimodular skew part.  A
unimodular skew form has a symplectic basis, so the matrices of the first kind are those of the
official forms in the symplectic bases of their skew parts.
-/

open Matrix Module
open StableMappingClass (BirmanCraggs.IsSeifertForm BirmanCraggs.Idx)

namespace Published2.Links.Seifert

variable {M : Type*} [AddCommGroup M]

/-- **Seifert forms agree**: an integer bilinear form is an official abstract Seifert form exactly
when its matrix in some basis is a Seifert form in the sense of
`StableMappingClass.BirmanCraggs.IsSeifertForm`. -/
theorem isSeifertForm_iff_exists_basis (V : LinearMap.BilinForm ℤ M) :
    V.IsSeifertForm ↔ ∃ (g : ℕ) (b : Basis (BirmanCraggs.Idx g) ℤ M),
      BirmanCraggs.IsSeifertForm (LinearMap.BilinForm.toMatrix b V) := by
  have hskew : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ M),
      LinearMap.BilinForm.toMatrix b (V - V.flip) =
        LinearMap.BilinForm.toMatrix b V - (LinearMap.BilinForm.toMatrix b V)ᵀ := fun b => by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply]
  constructor
  · rintro ⟨n, b, hb⟩
    rw [hskew] at hb
    set A := LinearMap.BilinForm.toMatrix b V
    have hA : (A - Aᵀ)ᵀ = -(A - Aᵀ) := by rw [transpose_sub, transpose_transpose, neg_sub]
    obtain ⟨⟨g, rfl⟩, -⟩ := exists_transpose_mul_mul_eq_pairsMatrix_int _ hA hb
    obtain ⟨P, hP, hPA⟩ := exists_transpose_mul_mul_eq_of_skew_unimodular
      (S' := reindex finSumFinEquiv finSumFinEquiv (-Matrix.J (Fin g) ℤ)) hA
      (by rw [reindex_apply, transpose_submatrix, transpose_neg, J_transpose, submatrix_neg]; rfl)
      hb (by
        rw [det_reindex_self, det_neg]
        exact (IsUnit.pow _ isUnit_one.neg).mul (isUnit_det_J _ _))
    set c := b.map (toLinearEquiv b P hP)
    have hc : b.toMatrix c = P := by
      ext i j
      simp [c, Basis.toMatrix_apply, Finsupp.single_apply]
    refine ⟨g, c.reindex finSumFinEquiv.symm, ?_⟩
    have h₁ : LinearMap.BilinForm.toMatrix (c.reindex finSumFinEquiv.symm) V =
        (Pᵀ * A * P).submatrix finSumFinEquiv finSumFinEquiv := by
      rw [← hc, LinearMap.BilinForm.toMatrix_mul_basis_toMatrix]
      ext i j
      simp [LinearMap.BilinForm.toMatrix_apply]
    have h₂ : Pᵀ * A * P - (Pᵀ * A * P)ᵀ = Pᵀ * (A - Aᵀ) * P := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc]
    rw [BirmanCraggs.IsSeifertForm, h₁]
    change (Pᵀ * A * P - (Pᵀ * A * P)ᵀ).submatrix finSumFinEquiv finSumFinEquiv = _
    rw [h₂, hPA]
    ext i j
    simp
  · rintro ⟨g, b, hb⟩
    rw [Checks.SeifertForm.isSeifertForm_iff_isUnit_det b, hskew, hb, det_neg]
    exact (IsUnit.pow _ isUnit_one.neg).mul (isUnit_det_J _ _)

/-- Every official `AbstractSeifertForm` has in some basis a matrix that is a Seifert form in the
sense of `StableMappingClass.BirmanCraggs.IsSeifertForm`. -/
theorem exists_isSeifertForm_toMatrix (U : AbstractSeifertForm) :
    ∃ (g : ℕ) (b : Basis (BirmanCraggs.Idx g) ℤ (Fin U.rank → ℤ)),
      BirmanCraggs.IsSeifertForm (LinearMap.BilinForm.toMatrix b U.form) :=
  (isSeifertForm_iff_exists_basis _).1 U.isSeifertForm

/-- Every Seifert form in the sense of `StableMappingClass.BirmanCraggs.IsSeifertForm` is the matrix
of an official `AbstractSeifertForm` in some basis. -/
theorem exists_abstractSeifertForm_toMatrix_eq {g : ℕ}
    {S : Matrix (BirmanCraggs.Idx g) (BirmanCraggs.Idx g) ℤ} (hS : BirmanCraggs.IsSeifertForm S) :
    ∃ (U : AbstractSeifertForm) (b : Basis (BirmanCraggs.Idx g) ℤ (Fin U.rank → ℤ)),
      LinearMap.BilinForm.toMatrix b U.form = S := by
  set b := (Pi.basisFun ℤ (Fin (g + g))).reindex finSumFinEquiv.symm
  have h : LinearMap.BilinForm.toMatrix b (Matrix.toBilin b S) = S :=
    LinearMap.BilinForm.toMatrix_toBilin b S
  exact ⟨⟨g + g, Matrix.toBilin b S,
    (isSeifertForm_iff_exists_basis _).2 ⟨g, b, h.symm ▸ hS⟩⟩, b, h⟩

end Published2.Links.Seifert
