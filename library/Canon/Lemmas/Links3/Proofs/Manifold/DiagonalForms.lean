import Canon.Lemmas.Knot.SliceRibbon.Lisca.Proofs.Definite.Glue
import Canon.Manifold.Diagonalisation.Proofs

/-!
# The diagonalisation of negative definite intersection forms

The proof of Lisca's theorem has the diagonalisation of the negative definite intersection forms of
all closed oriented four-manifolds as a hypothesis, `Knot.SliceRibbon.Lisca.Definite.DiagonalForms`.
It is the second half of Donaldson's theorem and holds.

## Main results

* `Published3.Links.DiagonalForms.diagonalForms`
-/

namespace Published3.Links.DiagonalForms

/-- The diagonalisation of negative definite intersection forms that the proofs suppose is that of
Donaldson's theorem, `exists_basis_intersectionForm_eq_neg_one`. -/
theorem diagonalForms : Knot.SliceRibbon.Lisca.Definite.DiagonalForms := fun M =>
  (BordismB.ClosedOrientedManifold.exists_basis_intersectionForm_eq_neg_one_proved M).2

end Published3.Links.DiagonalForms
