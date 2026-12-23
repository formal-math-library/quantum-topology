import Canon.Lemmas.HigherFusion.Suspension.ProductUnique
import Canon.Lemmas.Supplements.Suspension.InducedStructure
import Canon.Lemmas.TensorCat.Suspension.BoxFields
import Canon.Lemmas.TensorCat.Suspension.PairingExists
import Canon.Lemmas.TensorCat.Suspension.UnitFields
import Canon.TensorCat.Suspension

/-!
# The suspension of a braided fusion category

For chosen products over a braided fusion category `B`, the module categories are the suspension
of `B`: their monoidal structure extends that of the delooping along the inclusion, and the
product is the relative Deligne product.

## Main definitions and results

* `HigherFusion.Suspension.deloopingExtension`: the extension of the delooping.
* `HigherFusion.Suspension.suspensionData`: the data of the product, and
  `HigherFusion.Suspension.nonempty_relativeDeligneTensor`: for a fusion category they exist.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory Limits TensorCat
open TensorCat.Suspension
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HigherFusion.Suspension

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (B : Type (max u v)) [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]
  [BraidedCategory B] [TensorCat.IsFusion k B]

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopLeftAction

attribute [local instance] mopIsMultifusion

/-- The chosen products over `B` extend the monoidal structure of the delooping, for the reversed
braiding, along the inclusion. -/
def deloopingExtension (P : Products.{w, v, max u v} k Bᴹᵒᵖ) :
    @DeloopingExtension k _ B _ _ _ _ (reverseBraiding B) _ _ _ P.monoidalBicategory :=
  @DeloopingExtension.mk k _ B _ _ _ _ (reverseBraiding B) _ _ _ _ (extension k B P)
    (Bicategory.Equivalence.id _)

/-- The chosen products over `B` exhibit the product as the relative Deligne product for the
reversed braiding. -/
def suspensionData (P : Products.{w, v, max u v} k Bᴹᵒᵖ) :
    @RelativeDeligneTensor k _ B _ _ _ _ (reverseBraiding B) _ _ _ P.monoidalBicategory :=
  @RelativeDeligneTensor.mk k _ B _ _ _ _ (reverseBraiding B) _ _ _ _
    (fun X Y => P.balanced X Y)
    (fun X Y => P.isRelativeDeligneProduct_balanced X Y)
    (fun X Y y => P.balancedLeftLinear X Y y)
    (fun X Y a x {_ _} g => lineator_natural (P.isUniversal X Y).crossed a x g)
    (fun X Y a x b y => lineator_balancing (P.isUniversal X Y).crossed a x b y)
    (fun F G x y => P.balancedBoxMap F G x y)
    (fun {_ _ _ _} F G {_ _ _ _} f g => P.balancedBoxMap_natural F G f g)
    (fun F G x b y => P.balancedBoxMap_balancing F G x b y)
    (fun F G a x y => P.balancedBoxMap_lineator F G a x y)
    (fun η θ x y => P.balancedBoxMap_map₂ η θ x y)
    (fun F F' G G' x y => P.balancedBoxMap_comp F F' G G' x y)
    (fun _ _ x y => P.balancedBoxMap_id x y) inferInstance

/-- **The module categories with chosen products are the suspension of `B`**, for the reversed
braiding. -/
theorem nonempty_relativeDeligneTensor (P : Products.{w, v, max u v} k Bᴹᵒᵖ) :
    Nonempty (@RelativeDeligneTensor k _ B _ _ _ _ (reverseBraiding B) _ _ _
      P.monoidalBicategory) :=
  ⟨suspensionData k B P⟩

end HigherFusion.Suspension

end
