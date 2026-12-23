import Canon.HigherFusion.BraidedDelooping

/-!
# The delooping with the braiding as interchange

The delooping of a braided category `B` has the inverse braiding as interchange. With the braiding
itself it is the delooping of the same category with the reversed braiding, in which the formulas
are shorter.

## Main definitions

* `HigherFusion.interchangeDelooping B`: this monoidal bicategory.
-/

universe v u

open CategoryTheory

namespace HigherFusion

/-- The delooping of `B` with the reversed braiding: the interchange takes `(f ≫ f') ⊗ (g ≫ g')` to
`(f ⊗ g) ≫ (f' ⊗ g')` by the braiding of `f'` and `g`. -/
noncomputable def interchangeDelooping (B : Type u) [Category.{v} B] [MonoidalCategory B]
    [BraidedCategory B] : Bicategory.MonoidalBicategory (MonoidalSingleObj B) where
  toTensorAssociator := deloopTensorAssociator B
  pentagonator := deloopPentagonator B
  associahedron := deloopPentagonator_associahedron B
  tensorUnit := deloopTensorUnit B
  twoUnitors := deloopTwoUnitors B
  unitPrism₂ := deloopTwoUnitors_unitPrism₂ B
  unitPrism₃ := deloopTwoUnitors_unitPrism₃ B

end HigherFusion
