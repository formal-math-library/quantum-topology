import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.GroupoidFibres
import Canon.FieldTheoryResults.Dicategory.Data

/-!
# Identities of equal objects

A morphism `f : x ⟶ y` is an identity up to an equality of its ends when `x = y` and `f` is the
identity after this equality. The library says this as the class `FieldTheoryResults.IsEqToHom`, for all
categories, and as the proposition `Canon.IsEqToHom`, for small categories of the lowest universe.

## Main results

* `Published.Links.EqToHom.isEqToHom_iff`: the two predicates agree.
-/

open CategoryTheory

namespace Published.Links.EqToHom

/-- **The two notions of an identity of equal objects agree**: in every category in which both are
defined, a morphism satisfies `Canon.IsEqToHom` exactly when it satisfies `FieldTheoryResults.IsEqToHom`. -/
theorem isEqToHom_iff {C : Type} [Category.{0} C] {x y : C} (f : x ⟶ y) :
    Canon.IsEqToHom f ↔ FieldTheoryResults.IsEqToHom f :=
  ⟨fun h => ⟨h⟩, fun h => h.exists_eq⟩

end Published.Links.EqToHom
