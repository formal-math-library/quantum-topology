import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.TensorCat.RibbonStructure

/-!
# Ribbon structures and ribbon categories

On a braided monoidal category with duals, a ribbon structure in the sense of
`TensorCat.RibbonStructure` is the same as a ribbon category in the sense of
`Canon.RibbonCategory`. `TensorCat.toOtherRibbonCategory` is the passage from the first to the
second, and `TensorCat.otherTwist`, which goes back, has the automorphisms
`TensorCat.RibbonStructure.twistAut` as its components.

## Main results

* `Published2.Links.RibbonStructures.ribbonStructureEquiv`: the two structures agree.
* `Published2.Links.RibbonStructures.otherTwist_app`: their twists agree.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published2.Links.RibbonStructures

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- On every braided monoidal category with duals, the ribbon structures in the sense of
`TensorCat.RibbonStructure` are the ribbon categories in the sense of `Canon.RibbonCategory`, by
`TensorCat.toOtherRibbonCategory`. -/
def ribbonStructureEquiv : RibbonStructure C ≃ Canon.RibbonCategory C where
  toFun r := toOtherRibbonCategory r.twist r.isRibbon
  invFun _ := ⟨otherTwist C, isRibbon_otherTwist C⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {C}

/-- The component at an object of the twist `TensorCat.otherTwist` of a ribbon category is the twist
`TensorCat.RibbonStructure.twistAut` of that object in the corresponding ribbon structure. -/
theorem otherTwist_app [r : Canon.RibbonCategory C] (X : C) :
    (otherTwist C).app X = ((ribbonStructureEquiv C).symm r).twistAut X :=
  rfl

end Published2.Links.RibbonStructures
