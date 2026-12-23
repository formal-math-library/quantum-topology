import Canon.Lemmas.Links2.Proofs.QuantumTorus.Based
import Canon.Lemmas.QuantumTorus.FractionField
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.FractionHom

/-!
# The skew field of fractions of the quantum torus of an integer matrix

The skew field of fractions `Canon.BasedQuantumTorus.FractionRing u L` of the proofs is the official
`Skein.QuantumTorus.FractionField` of the form of the matrix, by the isomorphism that extends
`Published2.Links.QuantumTorus.basedEquiv`.

## Main definitions

* `Published2.Links.QuantumTorus.basedFractionEquiv`: the isomorphism.
-/

noncomputable section

namespace Published2.Links.QuantumTorus

open Skein.QuantumTorus Canon.BasedQuantumTorus

variable {R : Type*} [CommRing R] [IsDomain R] {ι : Type*} [Fintype ι] (u : Rˣ) (L : Matrix ι ι ℤ)

/-- The official skew field of fractions of the quantum torus of the form of a matrix is the skew
field of fractions of the quantum torus of the matrix in the proofs. -/
def basedFractionEquiv : FractionField R u (matrixForm L) ≃ₐ[R] FractionRing u L :=
  OreLocalization.congrAlgEquiv (basedEquiv u L)

/-- The isomorphism extends the one of the quantum tori. -/
theorem basedFractionEquiv_toFractionField (x : Skein.QuantumTorus R u (matrixForm L)) :
    basedFractionEquiv u L (toFractionField u (matrixForm L) x) =
      toFractionRing u L (basedEquiv u L x) :=
  OreLocalization.congrAlgEquiv_numeratorHom _ x

/-- The isomorphism sends the official generators to the monomials. -/
@[simp]
theorem basedFractionEquiv_e (a : ι → ℤ) :
    basedFractionEquiv u L (toFractionField u (matrixForm L) (e u (matrixForm L) a)) =
      toFractionRing u L (monomial u L a) := by
  rw [basedFractionEquiv_toFractionField, basedEquiv_e]

end Published2.Links.QuantumTorus
