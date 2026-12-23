/-
The axioms of a monoidal homomorphism for the comparison of products.
-/
import Canon.Lemmas.HigherFusion.Suspension.Pastings

/-!
# The two axioms of the monoidal comparison

Both sides of each axiom are pastings between module functors out of products of copies of the
regular module category. At pure objects their values are coherence morphisms of the braided
category, with braidings against units only, so they agree.

## Main results

* `HigherFusion.Suspension.omegaCell_hta1`, `HigherFusion.Suspension.constraintCells_hta2`.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory TensorCat
open TensorCat.Suspension
open scoped CategoryTheory.Prod

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace HigherFusion.Suspension

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] [BraidedCategory B]

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear

variable [IsMultifusion k Bᴹᵒᵖ] (P : Products.{w, v, u} k Bᴹᵒᵖ)

set_option maxHeartbeats 1000000 in
/-- The associativity cells satisfy the first axiom of a monoidal homomorphism. -/
theorem omegaCell_hta1 : TensorComparison.HTA1 (S := (interchangeDelooping B).toTensorAssociator)
    (S' := P.assocData) (chiTrans P) (fun _ _ _ => omegaCell P)
    (interchangeDelooping B).pentagonator P.pentagonator := by
  intro A₁ A₂ A₃ A₄
  dsimp only [TensorComparison.hta1Left, TensorComparison.hta1Right, TensorComparison.hta1Source,
    TensorComparison.hta1Target, TensorComparison.χApp, TensorComparison.χNat,
    TensorComparison.ωFig, TensorAssociator.tensorIso33, Pseudofunctor.mapComp₃,
    chiTrans_nat, chiTrans_app_chosen, inclusion_obj, inclusion_map, inclusion_mapId,
    inclusion_mapComp, inclusion_map₂, interchangeDelooping, deloop_tensorHom, deloop_assocApp,
    deloop_id, deloopPentagonator, Products.assocData_tensorHom, Products.assocData_tensorObj,
    Products.tensor_obj, Products.tensor_map, Products.assocData_assocApp,
    Products.assocData_assocNat, Products.pentagonator,
    bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_inv, deloop_comp]
  refine P.ext₄ fun x₁ x₂ x₃ x₄ => ?_
  obtain ⟨a⟩ := x₁
  obtain ⟨b⟩ := x₂
  obtain ⟨c⟩ := x₃
  obtain ⟨d⟩ := x₄
  apply HasValue.eq
  repeat first
    | with_reducible apply HasValue.comp
    | with_reducible apply HasValue.whiskerLeft
    | with_reducible apply HasValue.whiskerRight
    | with_reducible apply HasValue.tensorHomIso
    | with_reducible exact hasValue_id _ _
    | with_reducible exact hasValue_idNat _ _
    | with_reducible exact hasValue_idNatInv _ _
    | with_reducible exact hasValue_omegaCell _ _ _ _
    | with_reducible exact hasValue_chiCellInv _ _ _ _ _
    | with_reducible exact hasValue_actByMap _ _
    | with_reducible exact hasValue_actByOne _
    | with_reducible exact hasValue_actByComp _ _ _
    | with_reducible exact hasValue_actByComp_inv _ _ _
    | with_reducible exact hasValue_pentagonCell _ _ _ _ _
    | with_reducible exact hasValue_assocNatIso _ _ _ _ _ _ _
    | with_reducible exact hasValue_refl _ _
    | with_reducible exact hasValue_associator _ _ _ _
    | with_reducible exact hasValue_associatorInv _ _ _ _
    | with_reducible exact hasValue_tensorIdIso _ _ _
    | with_reducible exact hasValue_tensorIdIsoInv _ _ _
    | with_reducible exact hasValue_tensorator _ _ _ _ _ _ _
    | with_reducible exact hasValue_tensoratorInv _ _ _ _ _ _ _
    | with_reducible apply HasValue.symm_symm
    | with_reducible apply HasValue.symm
    | with_reducible apply HasValue.tensorNat
    | with_reducible exact mapsHom_id _
    | with_reducible exact mapsHom_mul _ _ _
    | with_reducible exact mapsHom_act _ _
    | with_reducible apply MapsHom.map_comp
    | with_reducible apply MapsHom.comp
    | with_reducible apply mapsHom_tensorHom
    | with_reducible apply mapsHom_assocHom_id
  apply Quiver.Hom.unmop_inj
  simp only [unmop_comp, unmop_id, Quiver.Hom.unmop_mop, id_tensorHom, tensorHom_id,
    Category.id_comp, Category.comp_id, MonoidalCategory.id_whiskerRight, unitPentagon,
    tensorIso_hom, Iso.trans_hom, Iso.refl_hom, tensorδ, braiding_inv_tensorUnit_left]
  monoidal

set_option maxHeartbeats 1000000 in
/-- The constraint cells satisfy the second axiom of a monoidal homomorphism. -/
theorem constraintCells_hta2 :
    TensorComparison.HTA2 (S := (interchangeDelooping B).toTensorAssociator) (S' := P.assocData)
      (U := (interchangeDelooping B).tensorUnit) (U' := P.tensorUnit) (chiTrans P)
        (𝟙 (regularObj k B))
      (fun _ _ _ => omegaCell P) (fun _ => gammaCell P) (fun _ => deltaCell P)
      (interchangeDelooping B).twoUnitors P.twoUnitors := by
  intro A₁ A₂
  simp only [TensorComparison.hta2Right, interchangeDelooping]
  rw [deloop_μFig]
  dsimp only [TensorComparison.hta2Left, TensorComparison.hta2Right, TensorComparison.hta2Source,
    TensorComparison.δFig, TensorComparison.γFig, TensorComparison.χApp, TensorComparison.χNat,
    TensorComparison.ωFig, TensorAssociator.tensorIso13, TwoUnitors.μFig, Pseudofunctor.mapComp₃,
    chiTrans_nat, chiTrans_app_chosen, inclusion_obj, inclusion_map, inclusion_mapId,
    inclusion_mapComp, inclusion_map₂, interchangeDelooping, deloop_tensorHom, deloop_assocApp,
    deloop_id, deloopTwoUnitors, TwoUnitors.middleApp, deloop_rInvApp, deloop_rUnitIso,
    inclusion_map₂Iso,
    deloop_lApp,
    deloop_rApp, Products.assocData_tensorHom, Products.assocData_tensorObj,
    Products.tensor_obj, Products.tensor_map, Products.assocData_assocApp,
    Products.assocData_assocNat, Products.twoUnitors, TwoUnitors.ofInverse,
    Products.tensorUnit_lApp,
    Products.tensorUnit_rApp,
    bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_inv, deloop_comp]
  refine P.ext₂ fun x₁ x₂ => ?_
  obtain ⟨a⟩ := x₁
  obtain ⟨b⟩ := x₂
  apply HasValue.eq
  repeat first
    | with_reducible apply HasValue.comp
    | with_reducible apply HasValue.whiskerLeft
    | with_reducible apply HasValue.whiskerRight
    | with_reducible apply HasValue.tensorHomIso
    | with_reducible exact hasValue_gammaInv _ _
    | with_reducible exact hasValue_deltaInv _ _
    | with_reducible exact hasValue_actCompInv _ _ _
    | with_reducible exact hasValue_middleTriangle _ _ _
    | with_reducible exact hasValue_rCounitIso _ _
    | with_reducible exact hasValue_rCounitIsoInv _ _
    | with_reducible exact hasValue_id _ _
    | with_reducible exact hasValue_omegaCell _ _ _ _
    | with_reducible exact hasValue_chiCellInv _ _ _ _ _
    | with_reducible exact hasValue_actByMap _ _
    | with_reducible exact hasValue_actMapIso _ _
    | with_reducible exact hasValue_actByOne _
    | with_reducible exact hasValue_actByComp_inv _ _ _
    | with_reducible exact hasValue_assocNatIso _ _ _ _ _ _ _
    | with_reducible exact hasValue_refl _ _
    | with_reducible exact hasValue_associator _ _ _ _
    | with_reducible exact hasValue_associatorInv _ _ _ _
    | with_reducible exact hasValue_leftUnitor _ _
    | with_reducible exact hasValue_leftUnitorInv _ _
    | with_reducible exact hasValue_rightUnitor _ _
    | with_reducible exact hasValue_tensorIdIso _ _ _
    | with_reducible exact hasValue_tensorator _ _ _ _ _ _ _
    | with_reducible exact hasValue_tensoratorInv _ _ _ _ _ _ _
    | with_reducible apply HasValue.symm
    | with_reducible apply HasValue.symmInv
    | with_reducible apply HasValue.tensorHomIsoInv
    | with_reducible apply HasValue.trans
    | with_reducible apply HasValue.transInv
    | with_reducible apply HasValue.whiskerLeftIso
    | with_reducible apply HasValue.whiskerRightIso
    | with_reducible exact mapsHom_id _
    | with_reducible exact mapsHom_mul _ _ _
    | with_reducible exact mapsHom_act _ _
    | with_reducible apply MapsHom.map_comp
    | with_reducible apply MapsHom.comp
  apply Quiver.Hom.unmop_inj
  simp only [unmop_comp, unmop_id, Quiver.Hom.unmop_mop, id_tensorHom, tensorHom_id,
    Category.id_comp, Category.comp_id, MonoidalCategory.id_whiskerRight, tensorδ,
    braiding_inv_tensorUnit_left]
  monoidal

end HigherFusion.Suspension

end
