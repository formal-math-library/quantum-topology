import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.TensorCat.RibbonStructure

/-!
# Ribbon structures

Some proofs use the ribbon categories `Canon.RibbonCategory`, which are given by the twist of each
object. On a braided monoidal category with duals they are the same data as the official ribbon
structures `TensorCat.RibbonStructure`, which are given by an automorphism of the identity functor.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- **Ribbon structures.** On every braided monoidal category with right duals the official ribbon
structures and those of `Canon.RibbonCategory` correspond one to one, and corresponding structures
have the same twist at every object. -/
theorem ribbonStructure_agreement :
    ∃ e : TensorCat.RibbonStructure C ≃ Canon.RibbonCategory C,
      ∀ (r : TensorCat.RibbonStructure C) (X : C), (e r).twist X = r.twistAut X :=
  ⟨{ toFun := fun r => TensorCat.toOtherRibbonCategory r.twist r.isRibbon
     invFun := fun _ => ⟨TensorCat.otherTwist C, TensorCat.isRibbon_otherTwist C⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ _ => rfl⟩

end Published3.Links
