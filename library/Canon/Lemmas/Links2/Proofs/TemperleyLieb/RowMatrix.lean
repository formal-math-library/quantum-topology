import Canon.Bridge.Proofs.GilmerMasbaum.RowCrossings
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.TensorSpace

/-!
# Morphisms of the Temperley–Lieb category as matrices

The proofs read a combination of planar matchings as a matrix between tensor powers of a module of
rank two with an alternating form. This is the transposed matrix of the official map of the
combination of diagrams, for the official form at `q = -1`.
-/

namespace Published2.Links.TemperleyLieb

open CategoryTheory Canon Published3.TemperleyLieb

/-- The pair of forms of the proofs is the official form at `q = -1` with its inverse. -/
theorem formUnit_isSnakePair_skewForm (κ : Type*) [CommRing κ] :
    formUnit (isSnakePair_skewForm κ) = quantumForm (-1 : κˣ) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [formUnit, quantumForm, skewForm]

/-- For every commutative ring and every loop value, the matrix of a morphism in the proofs is the
transposed official matrix of the combination of diagrams, for the alternating form. -/
theorem rowMatrix_eq_officialMatrix {κ : Type*} [CommRing κ] {δ : κ} {n m : ℕ}
    (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    TL.rowMatrix f = (officialMatrix (quantumForm (-1 : κˣ)) δ n m f).transpose := by
  refine LinearMap.congr_fun (f := TL.rowMatrix)
    (g := (Matrix.transposeLinearEquiv _ _ κ κ).toLinearMap ∘ₗ
      officialMatrix (quantumForm (-1 : κˣ)) δ n m) ((TL.basis δ n m).ext fun D => ?_) f
  rw [TL.basis_apply, TL.rowMatrix_diagram, weightMatrix_eq_tensorMatrix (isSnakePair_skewForm κ),
    formUnit_isSnakePair_skewForm, ← TL.basis_apply]
  exact congrArg Matrix.transpose (officialMatrix_basis _ _ D).symm

end Published2.Links.TemperleyLieb
