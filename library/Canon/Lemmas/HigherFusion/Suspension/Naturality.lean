/-
The constraint cells of the comparison of products are natural.
-/
import Canon.Lemmas.HigherFusion.Suspension.Pastings

/-!
# Naturality of the constraint cells

The associativity and unit cells of the multiplication are modifications between the composites
formed from the comparison of tensor products: read at pure objects, the two sides are the two
sides of the associativity and unitality of the interchange of a braided category.

## Main results

* `HigherFusion.Suspension.omegaCell_natural`, `HigherFusion.Suspension.gammaCell_natural`,
  `HigherFusion.Suspension.deltaCell_natural`.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory TensorCat
open TensorCat.Suspension
open scoped CategoryTheory.Prod

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HigherFusion.Suspension

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] [BraidedCategory B]

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear

variable [IsMultifusion k Bᴹᵒᵖ] (P : Products.{w, v, u} k Bᴹᵒᵖ)

set_option maxHeartbeats 1000000 in
/-- The associativity cell at three 1-morphisms. -/
theorem omegaCell_square (X Y Z : B) :
    P.tensorHom (P.tensorHom (actByHom (k := k) X) (actByHom (k := k) Y)) (actByHom (k := k) Z) ◁
        (omegaCell P).hom ≫
      (pasteNat (P.assocNatIso (actByHom (k := k) X) (actByHom Y) (actByHom Z))
        (pasteNat (P.assocData.tensorNat (u := actByHom (k := k) X)
            (v := P.tensorHom (actByHom (k := k) Y) (actByHom (k := k) Z)) (idNat (actByHom X))
            (chiCell P Y Z))
          (chiCell P X (Y ⊗ Z)))).hom =
    (pasteNat (P.assocData.tensorNat (chiCell P X Y) (idNat (actByHom Z)))
        (pasteNat (chiCell P (X ⊗ Y) Z)
          ((actComp ((X ⊗ Y) ⊗ Z) (𝟙_ B)).symm ≪≫
            (actMapIso (k := k) (ρ_ ((X ⊗ Y) ⊗ Z) ≪≫ α_ X Y Z ≪≫ (λ_ (X ⊗ (Y ⊗ Z))).symm)) ≪≫
            actComp (𝟙_ B) (X ⊗ (Y ⊗ Z))))).hom ≫
      (omegaCell P).hom ▷ actByHom (X ⊗ (Y ⊗ Z)) := by
  dsimp only [Products.assocData_tensorHom]
  refine P.ext₃ fun x y z => ?_
  obtain ⟨a⟩ := x
  obtain ⟨b⟩ := y
  obtain ⟨c⟩ := z
  apply HasValue.eq
  repeat first
    | with_reducible apply HasValue.comp
    | with_reducible apply HasValue.whiskerLeft
    | with_reducible apply HasValue.whiskerRight
    | with_reducible exact hasValue_actCompInv _ _ _
    | with_reducible exact hasValue_idNat _ _
    | with_reducible exact hasValue_omegaCell _ _ _ _
    | with_reducible exact hasValue_chiCell _ _ _ _ _
    | with_reducible exact hasValue_actMapIso _ _
    | with_reducible exact hasValue_actByComp _ _ _
    | with_reducible exact hasValue_assocNatIso _ _ _ _ _ _ _
    | with_reducible apply HasValue.pasteNat
    | with_reducible apply HasValue.tensorNat
    | with_reducible apply HasValue.trans
    | with_reducible exact mapsHom_id _
    | with_reducible exact mapsHom_mul _ _ _
    | with_reducible exact mapsHom_act _ _
    | with_reducible apply MapsHom.comp
  apply Quiver.Hom.unmop_inj
  simp only [unmop_comp, Iso.trans_hom, Iso.symm_hom, unmop_id, Quiver.Hom.unmop_mop,
    id_tensorHom, tensorHom_id,
    Category.id_comp, Category.assoc]
  rw [← tensor_associativity]
  monoidal

set_option maxHeartbeats 1000000 in
/-- The left unit cell at a 1-morphism. -/
theorem gammaCell_square (X : B) :
    P.tensorHom (𝟙 (regularObj k B)) (actByHom (k := k) X) ◁ (gammaCell P).hom ≫
      (pasteNat (P.assocData.tensorNat (u := 𝟙 (regularObj k B)) (v := actByHom (k := k) X)
          (x := 𝟙 (regularObj k B)) (u' := actByHom (k := k) (𝟙_ B))
          (Bicategory.leftUnitor _ ≪≫ (Bicategory.rightUnitor _).symm ≪≫
            Bicategory.whiskerLeftIso _ (mulLeftOne (A := Bᴹᵒᵖ) k).symm) (idNat (actByHom X)))
        (pasteNat (chiCell P (𝟙_ B) X)
          ((actComp (𝟙_ B ⊗ X) (𝟙_ B)).symm ≪≫
            (actMapIso (k := k) (ρ_ (𝟙_ B ⊗ X) ≪≫ λ_ X ≪≫ (λ_ X).symm)) ≪≫ actComp (𝟙_ B) X))).hom =
      (P.leftNatIso (actByHom X)).hom ≫ (gammaCell P).hom ▷ actByHom X := by
  dsimp only [Products.assocData_tensorHom, Bicategory.whiskerLeftIso_hom]
  refine extLeftMop P fun x => ?_
  obtain ⟨a⟩ := x
  apply HasValue.eq
  repeat first
    | with_reducible apply HasValue.comp
    | with_reducible apply HasValue.whiskerLeft
    | with_reducible apply HasValue.whiskerRight
    | with_reducible exact hasValue_gammaCell _ _
    | with_reducible exact hasValue_leftNatIso _ _ _
    | with_reducible exact hasValue_actCompInv _ _ _
    | with_reducible exact hasValue_actOneSymm _
    | with_reducible exact hasValue_idNat _ _
    | with_reducible exact hasValue_chiCell _ _ _ _ _
    | with_reducible exact hasValue_actMapIso _ _
    | with_reducible exact hasValue_actByComp _ _ _
    | with_reducible exact hasValue_leftUnitor _ _
    | with_reducible exact hasValue_rightUnitorInv _ _
    | with_reducible apply HasValue.symm
    | with_reducible apply HasValue.pasteNat
    | with_reducible apply HasValue.tensorNat
    | with_reducible apply HasValue.trans
    | with_reducible apply HasValue.whiskerLeftIso
    | with_reducible exact mapsHom_mul _ _ _
    | with_reducible exact mapsHom_act _ _
    | with_reducible apply MapsHom.comp
  apply Quiver.Hom.unmop_inj
  simp only [unmop_comp, Iso.trans_hom, Iso.symm_hom, unmop_id, Quiver.Hom.unmop_mop,
    tensorHom_id,
    Category.id_comp, Category.assoc, tensorμ, braiding_tensorUnit_left]
  monoidal

set_option maxHeartbeats 1000000 in
/-- The right unit cell at a 1-morphism. -/
theorem deltaCell_square (X : B) :
    P.tensorHom (actByHom (k := k) X) (𝟙 (regularObj k B)) ◁ (deltaCell P).hom ≫
        (P.rightNatIso (actByHom X)).hom =
      (pasteNat (P.assocData.tensorNat (u := actByHom (k := k) X) (v := 𝟙 (regularObj k B))
          (y := 𝟙 (regularObj k B)) (v' := actByHom (k := k) (𝟙_ B)) (idNat (actByHom X))
          (Bicategory.leftUnitor _ ≪≫ (Bicategory.rightUnitor _).symm ≪≫
            Bicategory.whiskerLeftIso _ (mulLeftOne (A := Bᴹᵒᵖ) k).symm))
        (pasteNat (chiCell P X (𝟙_ B))
          ((actComp (X ⊗ 𝟙_ B) (𝟙_ B)).symm ≪≫
            (actMapIso (k := k) (ρ_ (X ⊗ 𝟙_ B) ≪≫ ρ_ X ≪≫ (λ_ X).symm)) ≪≫ actComp (𝟙_ B) X))).hom ≫
        (deltaCell P).hom ▷ actByHom X := by
  dsimp only [Products.assocData_tensorHom]
  refine extRightMop P fun x => ?_
  obtain ⟨a⟩ := x
  apply HasValue.eq
  repeat first
    | with_reducible apply HasValue.comp
    | with_reducible apply HasValue.whiskerLeft
    | with_reducible apply HasValue.whiskerRight
    | with_reducible exact hasValue_deltaCell _ _
    | with_reducible exact hasValue_rightNatIso _ _ _
    | with_reducible exact hasValue_actCompInv _ _ _
    | with_reducible exact hasValue_actOneSymm _
    | with_reducible exact hasValue_idNat _ _
    | with_reducible exact hasValue_chiCell _ _ _ _ _
    | with_reducible exact hasValue_actMapIso _ _
    | with_reducible exact hasValue_actByComp _ _ _
    | with_reducible exact hasValue_leftUnitor _ _
    | with_reducible exact hasValue_rightUnitorInv _ _
    | with_reducible apply HasValue.symm
    | with_reducible apply HasValue.pasteNat
    | with_reducible apply HasValue.tensorNat
    | with_reducible apply HasValue.trans
    | with_reducible apply HasValue.whiskerLeftIso
    | with_reducible exact mapsHom_mul _ _ _
    | with_reducible exact mapsHom_act _ _
    | with_reducible apply MapsHom.comp
  apply Quiver.Hom.unmop_inj
  simp only [unmop_comp, Iso.trans_hom, Iso.symm_hom, unmop_id, Quiver.Hom.unmop_mop,
    id_tensorHom,
    Category.id_comp, Category.assoc, tensorμ, braiding_tensorUnit_right]
  monoidal

/-- The associativity cells form a modification. -/
theorem omegaCell_natural :
    TensorComparison.AssocCellNatural (S := (interchangeDelooping B).toTensorAssociator)
      (S' := P.assocData) (F := inclusion k B) (chiTrans P) fun _ _ _ => omegaCell P :=
  fun f g h => omegaCell_square P f g h

/-- The left unit cells form a modification. -/
theorem gammaCell_natural :
    TensorComparison.LeftUnitCellNatural (S := (interchangeDelooping B).toTensorAssociator)
      (S' := P.assocData) (U := (interchangeDelooping B).tensorUnit)
      (U' := P.tensorUnit) (F := inclusion k B) (chiTrans P) (𝟙 (regularObj k B))
      fun _ => gammaCell P :=
  fun f => gammaCell_square P f

/-- The right unit cells form a modification. -/
theorem deltaCell_natural :
    TensorComparison.RightUnitCellNatural (S := (interchangeDelooping B).toTensorAssociator)
      (S' := P.assocData) (U := (interchangeDelooping B).tensorUnit)
      (U' := P.tensorUnit) (F := inclusion k B) (chiTrans P) (𝟙 (regularObj k B))
      fun _ => deltaCell P :=
  fun f => deltaCell_square P f

end HigherFusion.Suspension

end
