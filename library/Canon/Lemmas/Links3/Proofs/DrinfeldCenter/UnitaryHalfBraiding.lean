import Canon.Lemmas.Links3.Proofs.Category.UnitaryFusion
import Canon.Other.Proofs.Lemmas.Category.Center.UnitaryHalfBraiding
import Canon.Published3.TensorCat.UnitaryCenter

/-!
# Unitary half-braidings

The proofs call the half-braiding of an object of the Drinfeld centre unitary,
`Canon.DrinfeldCenter.IsUnitaryBraided`, when the adjoints of its isomorphisms are their inverses.
The objects with a unitary half-braiding form the official unitary Drinfeld centre.
-/

universe v u

open CategoryTheory

namespace Published3.Links.UnitaryHalfBraiding

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]

/-- **Unitary half-braidings.** The half-braiding of an object of the Drinfeld centre is unitary in
the sense of the proofs exactly when the object belongs to the official unitary centre. -/
theorem isUnitaryBraided_iff (U : Canon.MonoidalUnitaryStructure C) (X : Canon.DrinfeldCenter C) :
    letI := UnitaryFusion.daggerCategory U
    Canon.DrinfeldCenter.IsUnitaryBraided U X ↔ unitaryCenter C X :=
  Iff.rfl

end Published3.Links.UnitaryHalfBraiding
