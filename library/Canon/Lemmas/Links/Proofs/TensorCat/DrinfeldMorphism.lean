import Canon.Other.Proofs.Category.Ribbon
import Canon.TensorCat.Ribbon

/-!
# The Drinfeld morphism of a braided category with duals

The library has two definitions of the Drinfeld morphism `X ⟶ Xᘁᘁ`: `TensorCat.drinfeldMorphism`
and `Canon.drinfeldMorphism`. Both are defined for the objects of a braided monoidal category with
right duals, and they are equal.

## Main results

* `Published.Links.DrinfeldMorphism.drinfeldMorphism_eq`: the two morphisms are equal.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published.Links.DrinfeldMorphism

/-- The Drinfeld morphism `Canon.drinfeldMorphism` is the Drinfeld morphism
`TensorCat.drinfeldMorphism`: in every braided monoidal category with right duals, the two
morphisms from an object to its double dual are equal. -/
theorem drinfeldMorphism_eq {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (X : C) :
    Canon.drinfeldMorphism X = TensorCat.drinfeldMorphism X :=
  rfl

end Published.Links.DrinfeldMorphism
