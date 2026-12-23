import Canon.CategoryTheory.Dagger.Basic
import Canon.Other.Proofs.Lemmas.Category.Unitary.Positive

/-!
# Unitary morphisms

Some proofs call an isomorphism of a monoidal category with a unitary structure unitary when its
adjoint is its inverse, `Canon.MonoidalUnitaryStructure.IsUnitaryHom`. These are the official
unitary morphisms `CategoryTheory.IsUnitary` of the dagger category given by the unitary structure.
-/

universe v u

open CategoryTheory

namespace Published3.Links.UnitaryMorphism

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]

/-- The dagger category of a unitary structure. -/
@[implicit_reducible]
def daggerCategory (U : Canon.MonoidalUnitaryStructure C) : CategoryTheory.DaggerCategory C where
  dagger := U.dagger
  dagger_id := U.dagger_id'
  dagger_comp := U.dagger_comp
  dagger_dagger := U.dagger_dagger

/-- **Unitary morphisms.** A morphism is unitary for a unitary structure in the sense of the proofs
exactly when it is unitary in the dagger category of that structure. -/
theorem isUnitaryHom_iff (U : Canon.MonoidalUnitaryStructure C) {X Y : C} (f : X ⟶ Y) :
    letI := daggerCategory U
    U.IsUnitaryHom f ↔ CategoryTheory.IsUnitary f :=
  letI := daggerCategory U
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.hom_dagger_id, h.dagger_hom_id⟩⟩

end Published3.Links.UnitaryMorphism
