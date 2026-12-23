import Canon.Lemmas.CategoryTheory.CentralMonad.CentralizerOfConjCoend
import Canon.Lemmas.CategoryTheory.CentralMonad.OfCentralizer

/-!
# The universal dinatural family of a conjugation coend

A centralizer `Z` has the universal dinatural family `CategoryTheory.Centralizer.ι` of morphisms
`(Xᘁ ⊗ V) ⊗ X ⟶ Z(V)`. A conjugation coend of `V` stores a natural family `V ⊗ X ⟶ X ⊗ T`, and
`CategoryTheory.CentralMonad.unbend` turns it into a family `Xᘁ ⊗ V ⊗ X ⟶ T`. Families of
conjugation coends of all objects and centralizers determine each other, and the two dinatural
families agree up to the associator.

## Main results

* `Published.Links.Unbend.unbend_eq`: the family of a conjugation coend is that of the centralizer.
* `Published.Links.Unbend.ι_eq`: the family of every centralizer arises in this way.
* `Published.Links.Unbend.conjCoend_centralizerOfConjCoend`: the coends of this centralizer are the
  given ones.
-/

universe v u

namespace Published.Links.Unbend

open CategoryTheory MonoidalCategory CentralMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A conjugation coend is determined by its object and its natural family. -/
theorem conjCoend_ext {V : C} : ∀ {K K' : ConjCoend V}, K.T = K'.T → HEq K.u K'.u → K = K'
  | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, rfl, .rfl => rfl

variable [RightRigidCategory C]

/-- **The dinatural family of a conjugation coend is the one of the centralizer**: for all
conjugation coends `K V` of the objects `V`, the morphism `CategoryTheory.CentralMonad.unbend` is,
up to the associator, `CategoryTheory.Centralizer.ι` for the centralizer that the `K V` form. -/
theorem unbend_eq (K : ∀ V : C, ConjCoend V) (V X : C) :
    unbend (K V) X = (α_ (Xᘁ : C) V X).inv ≫ (centralizerOfConjCoend K).ι V X :=
  (Iso.inv_hom_id_assoc _ _).symm

/-- **The universal dinatural family of every centralizer** `CategoryTheory.Centralizer.ι` is, up to
the associator, `CategoryTheory.CentralMonad.unbend` for its conjugation coends. -/
theorem ι_eq (Z : Centralizer C) (V X : C) :
    Z.ι V X = (α_ (Xᘁ : C) V X).hom ≫ unbend (Z.conjCoend V) X := by
  rw [unbend, show (Z.conjCoend V).u X = bend (Z.leg V) X from rfl, bend, Equiv.symm_apply_apply,
    Centralizer.leg, Iso.hom_inv_id_assoc]

/-- The conjugation coends of the centralizer that the coends `K V` form are the `K V`. -/
theorem conjCoend_centralizerOfConjCoend (K : ∀ V : C, ConjCoend V) (V : C) :
    (centralizerOfConjCoend K).conjCoend V = K V :=
  conjCoend_ext rfl <| heq_of_eq <| funext fun X =>
    (congrArg (tensorLeftHomEquiv (V ⊗ X) X (Xᘁ : C) (K V).T) (unbend_eq K V X).symm).trans
      (bend_unbend (K V) X)

end Published.Links.Unbend
