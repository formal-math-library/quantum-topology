/-
The delooping and its inclusion read in the terms of the calculus of values.
-/
import Canon.Lemmas.HigherFusion.InterchangeDelooping
import Canon.Lemmas.HigherFusion.Suspension.Calculus
import Canon.Lemmas.HigherFusion.Suspension.Comparison.Chi
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Lemmas.HigherFusion.Suspension.StructureValues
import Canon.Lemmas.HigherFusion.Suspension.UnitorInverse

/-!
# Pastings at pure objects

The cells of the delooping and of its inclusion are rewritten in the terms of the calculus of
values, and their values at pure objects are recorded, so that the value of a pasting of such cells
at a pure object is found by applying the rules of the calculus from the outside in.

## Main results

* `HigherFusion.Suspension.deloop_rCounitIso`: the counit of the right unitor of the delooping.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory TensorCat
open TensorCat.Suspension
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HigherFusion.Suspension

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [MonoidalCategory B]
  [BraidedCategory B]

section Delooping

/-- The unit of the right unitor of the delooping. -/
theorem deloop_rUnitIso (X : MonoidalSingleObj B) :
    (deloopTensorUnit B).rUnitIso X = λ_ (𝟙_ B) := rfl

/-- The inverse right unitor of the delooping. -/
theorem deloop_rInvApp (X : MonoidalSingleObj B) :
    (deloopTensorUnit B).rInvApp X = (𝟙_ B : B) := rfl

/-- The counit of the right unitor of the delooping. -/
theorem deloop_rCounitIso (X : MonoidalSingleObj B) :
    ((deloopTensorUnit B).rCounitIso X).hom = (λ_ (𝟙_ B)).hom := by
  change (𝟙_ B ◁ ((ρ_ (𝟙_ B)).inv ≫ ((𝟙_ B ◁ (λ_ (𝟙_ B)).inv ≫
      (𝟙 (𝟙_ B) ▷ (𝟙_ B ⊗ 𝟙_ B) ≫ (α_ (𝟙_ B) (𝟙_ B) (𝟙_ B)).inv) ≫
        (λ_ (𝟙_ B)).hom ▷ 𝟙_ B) ≫ (λ_ (𝟙_ B)).hom)) ≫ (λ_ (𝟙_ B)).hom) =
    (λ_ (𝟙_ B)).hom
  monoidal

/-- The middle 2-unitor of the delooping, closed up by the counit of the right unitor. -/
theorem deloop_μFig (X Y : MonoidalSingleObj B) :
    (((deloopTwoUnitors B).μFig X Y).hom : (𝟙_ B ⊗ 𝟙_ B) ⊗ 𝟙_ B ⊗ (𝟙_ B ⊗ 𝟙_ B) ⟶ 𝟙_ B) =
      ((λ_ (𝟙_ B)).hom ⊗ₘ ((λ_ (𝟙_ B ⊗ 𝟙_ B)).hom ≫ (λ_ (𝟙_ B)).hom)) ≫ (λ_ (𝟙_ B)).hom := by
  change (𝟙_ B ⊗ 𝟙_ B) ◁ (λ_ (𝟙_ B ⊗ 𝟙_ B)).hom ≫ tensorδ (𝟙_ B) (𝟙_ B) (𝟙_ B) (𝟙_ B) ≫
      ((((deloopTensorUnit B).rCounitIso X).hom : 𝟙_ B ⊗ 𝟙_ B ⟶ 𝟙_ B) ⊗ₘ (λ_ (𝟙_ B)).hom) ≫
        (λ_ (𝟙_ B)).hom = _
  rw [deloop_rCounitIso]
  simp only [tensorδ, braiding_inv_tensorUnit_left]
  monoidal

end Delooping

variable [Preadditive B] [Linear k B] [MonoidalPreadditive B] [MonoidalLinear k B]

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear

variable [IsMultifusion k Bᴹᵒᵖ]

omit [BraidedCategory B] in
/-- The point goes to the regular module category. -/
theorem inclusion_obj (a : MonoidalSingleObj B) : (inclusion k B).obj a = regularObj k B := rfl

omit [BraidedCategory B] in
/-- A 1-morphism goes to the action by it. -/
theorem inclusion_map {a b : MonoidalSingleObj B} (X : a ⟶ b) :
    (inclusion k B).map X = actByHom (k := k) (X : B) := rfl

omit [BraidedCategory B] in
/-- The comparison with the identity. -/
theorem inclusion_mapId (a : MonoidalSingleObj B) :
    (inclusion k B).mapId a = mulLeftOne (A := Bᴹᵒᵖ) k := rfl

omit [BraidedCategory B] in
/-- The comparison with a composite. -/
theorem inclusion_mapComp {a b c : MonoidalSingleObj B} (X : a ⟶ b) (Y : b ⟶ c) :
    (inclusion k B).mapComp X Y = actComp (k := k) (X : B) (Y : B) := rfl

omit [BraidedCategory B] in
/-- A 2-morphism goes to the transformation of it. -/
theorem inclusion_map₂ {a b : MonoidalSingleObj B} {X Y : a ⟶ b} (f : X ⟶ Y) :
    (inclusion k B).map₂ f = mulLeftMap k (Quiver.Hom.mop (C := B) f) := rfl

omit [BraidedCategory B] in
/-- An invertible 2-morphism goes to the isomorphism of it. -/
theorem inclusion_map₂Iso {a b : MonoidalSingleObj B} {X Y : a ⟶ b} (e : X ≅ Y) :
    (inclusion k B).map₂Iso e = actMapIso (k := k) (B := B) (X := (X : B)) (Y := (Y : B)) e := rfl

/-- The component of the comparison of products. -/
theorem chiTrans_app_chosen (P : Products.{w, v, u} k Bᴹᵒᵖ)
    (a : MonoidalSingleObj B × MonoidalSingleObj B) :
    (chiTrans P).app a = (chosenMulHom P).hom := rfl

/-- The cells of the comparison of products. -/
theorem chiTrans_nat (P : Products.{w, v, u} k Bᴹᵒᵖ) {a b a' b' : MonoidalSingleObj B}
    (f : a ⟶ a') (g : b ⟶ b') :
    tensorComparisonNat (S := (interchangeDelooping B).toTensorAssociator) (S' := P.assocData)
      (chiTrans P) f g = chiCell P (f : B) (g : B) := rfl

/-- An inverse of the right unitor kept by the monoidal bicategory sends `x` to `x ⊠ 1`. -/
instance mapsRInvApp (P : Products.{w, v, u} k Bᴹᵒᵖ) {X : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ}
    (x : X.carrier) :
    Maps (P.tensorUnit.rInvApp X) x (P.pure (Y := regularObj k B) x (mop (𝟙_ B))) :=
  mapsRightInverse P (P.tensorUnit.rCounitIso X) x

/-- Its counit has the identity as value. -/
theorem hasValue_rCounitIso (P : Products.{w, v, u} k Bᴹᵒᵖ) {X : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ}
    (x : X.carrier) :
    HasValue (F := P.tensorUnit.rInvApp X ≫ P.rightHom X) (G := 𝟙 X) x
      (P.tensorUnit.rCounitIso X).hom (𝟙 x) :=
  .of_carried (carried_rightCounit P _ x)

/-- The inverted counit has the identity as value. -/
theorem hasValue_rCounitIsoInv (P : Products.{w, v, u} k Bᴹᵒᵖ)
    {X : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ} (x : X.carrier) :
    HasValue (F := 𝟙 X) (G := P.tensorUnit.rInvApp X ≫ P.rightHom X) x
      (P.tensorUnit.rCounitIso X).inv (𝟙 x) :=
  (hasValue_rCounitIso P x).inv (Category.id_comp _)

/-- The middle triangle has the identity as value. -/
theorem hasValue_middleTriangle (P : Products.{w, v, u} k Bᴹᵒᵖ)
    {X Y : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ} (x : X.carrier) (y : Y.carrier) :
    HasValue (y := P.pure x y) (y' := P.pure x y)
      (P.pure (P.pure (Y := regularObj k B) x (mop (𝟙_ B))) y)
      (P.middleTriangle X Y).hom (𝟙 (P.pure x y)) :=
  .of_carried (P.carried_middleTriangle x y)

end HigherFusion.Suspension

end
