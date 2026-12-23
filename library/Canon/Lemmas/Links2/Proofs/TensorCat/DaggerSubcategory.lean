import Canon.Lemmas.TensorCat.UnitarySubcategory
import Canon.Published2.DaggerSubcategory

/-!
# The dagger of a full subcategory

A full subcategory of a linear dagger category has the adjoints of the whole category. The dagger
`TensorCat.daggerFullSubcategory` with which the proofs treat fusion subcategories of unitary fusion
categories is the official one, `Published2.DaggerSubcategory.full`.

## Main statements

* `Published2.Links.DaggerSubcategory.daggerFullSubcategory_eq_full`
-/

universe v u

open CategoryTheory

namespace Published2.Links.DaggerSubcategory

/-- **The dagger of a full subcategory.** For every linear dagger category and every property `P` of
its objects the dagger of the proofs on the full subcategory of the objects with the property `P` is
the official one. -/
theorem daggerFullSubcategory_eq_full {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [TensorCat.DaggerCategory C] (P : ObjectProperty C) :
    TensorCat.daggerFullSubcategory P = Published2.DaggerSubcategory.full P :=
  rfl

end Published2.Links.DaggerSubcategory
