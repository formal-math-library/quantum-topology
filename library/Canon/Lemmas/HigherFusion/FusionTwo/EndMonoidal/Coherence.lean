import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.HigherFusion.FusionTwo.EndModifications
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.CellTrivialised

/-!
# Coherence of composition in `End_C(M)`

Every 2-morphism in the associahedron and in the two axioms on units of composition respects the
isomorphisms of components with identities, so the two pastings of each axiom agree.

## Main results

* `HigherFusion.LinearModuleEnd.pentagonator_associahedron`,
  `HigherFusion.LinearModuleEnd.unitPrism₂`, `HigherFusion.LinearModuleEnd.unitPrism₃`.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.LinearModuleEnd

open ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The component of the pentagonator compares the trivialisations of its two sides. -/
theorem pentagonator_cellApp (E F G H : LinearModuleEnd k A) (m : M) :
    cellApp k A ((pentagonator k A).app E F G H).hom m =
      (trivComp
          (trivComp (trivMap H.1.toPseudofunctor (Iso.refl (𝟙 (G.1.obj (F.1.obj (E.1.obj m))))))
            (Iso.refl (𝟙 (H.1.obj (G.1.obj (F.1.obj (E.1.obj m)))))))
          (trivComp (Iso.refl (𝟙 (H.1.obj (G.1.obj (F.1.obj (E.1.obj m))))))
            (trivComp (trivMap ((F.1.toPseudofunctor.comp G.1.toPseudofunctor).comp
                H.1.toPseudofunctor) (Iso.refl (𝟙 (E.1.obj m))))
              (Iso.refl (𝟙 (H.1.obj (G.1.obj (F.1.obj (E.1.obj m)))))))) ≪≫
        (trivComp (Iso.refl (𝟙 (H.1.obj (G.1.obj (F.1.obj (E.1.obj m))))))
          (Iso.refl (𝟙 (H.1.obj (G.1.obj (F.1.obj (E.1.obj m))))))).symm).hom :=
  pentagonTransIso_app E.1.toPseudofunctor F.1.toPseudofunctor G.1.toPseudofunctor
    H.1.toPseudofunctor m

/-- The component of `λ` compares the trivialisations of its two sides. -/
theorem twoUnitors_lambda_cellApp (E F : LinearModuleEnd k A) (m : M) :
    cellApp k A ((twoUnitors k A).lambda E F).hom m =
      (trivComp (trivMap F.1.toPseudofunctor (Iso.refl (𝟙 (E.1.obj m))))
          (Iso.refl (𝟙 (F.1.obj (E.1.obj m)))) ≪≫
        (trivComp (Iso.refl (𝟙 (F.1.obj (E.1.obj m))))
          (Iso.refl (𝟙 (F.1.obj (E.1.obj m))))).symm).hom :=
  leftTwoUnitTransIso_app E.1.toPseudofunctor F.1.toPseudofunctor m

/-- The component of `μ` compares the trivialisations of its two sides. -/
theorem twoUnitors_mu_cellApp (E F : LinearModuleEnd k A) (m : M) :
    cellApp k A ((twoUnitors k A).mu E F).hom m =
      (trivComp (trivMap F.1.toPseudofunctor (Iso.refl (𝟙 (E.1.obj m))))
          (Iso.refl (𝟙 (F.1.obj (E.1.obj m)))) ≪≫
        (trivComp (Iso.refl (𝟙 (F.1.obj (E.1.obj m))))
          (trivComp (trivMap ((Pseudofunctor.id M).comp F.1.toPseudofunctor)
              (Iso.refl (𝟙 (E.1.obj m))))
            (Iso.refl (𝟙 (F.1.obj (E.1.obj m)))))).symm).hom :=
  middleTwoUnitTransIso_app E.1.toPseudofunctor F.1.toPseudofunctor m

/-- The component of `ρ` compares the trivialisations of its two sides. -/
theorem twoUnitors_rho_cellApp (E F : LinearModuleEnd k A) (m : M) :
    cellApp k A ((twoUnitors k A).rho E F).hom m =
      (Iso.refl (𝟙 (F.1.obj (E.1.obj m))) ≪≫
        (trivComp (Iso.refl (𝟙 (F.1.obj (E.1.obj m))))
          (trivComp (trivMap (F.1.toPseudofunctor.comp (Pseudofunctor.id M))
              (Iso.refl (𝟙 (E.1.obj m))))
            (Iso.refl (𝟙 (F.1.obj (E.1.obj m)))))).symm).hom :=
  rightTwoUnitTransIso_app E.1.toPseudofunctor F.1.toPseudofunctor m

set_option backward.isDefEq.respectTransparency false in
-- The components have large types, which unification unfolds at each of some two hundred steps.
set_option maxHeartbeats 1000000 in
/-- The associahedron axiom of composition. -/
theorem pentagonator_associahedron : (pentagonator k A).Associahedron := by
  intro E F G H K
  refine InducedBicategory.hom₂_ext (Subtype.ext
    (Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_))
  change cellApp k A _ m = cellApp k A _ m
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, TensorAssociator.tensorIso3,
    cellApp_comp, cellApp_id, cellApp_whiskerLeft, cellApp_whiskerRight, cellApp_associator_hom,
    cellApp_associator_inv, cellApp_leftUnitor_hom,
    cellApp_tensorHomIso,
    cellApp_tensorIdIso, cellApp_tensorator_inv, Category.assoc, Category.id_comp, Category.comp_id]
  simp only [cellApp_tensorator_hom]
  simp only [cellApp_inv]
  let o := K.1.obj (H.1.obj (G.1.obj (F.1.obj (E.1.obj m))))
  let e₀ := E.1.obj m
  let f₀ := F.1.obj e₀
  let g₀ := G.1.obj f₀
  let h₀ := H.1.obj g₀
  let r : ∀ x : M, 𝟙 x ≅ 𝟙 x := fun x => Iso.refl (𝟙 x)
  let S := tensorAssociator k A
  refine IsTriv.eq (eg := ?eg) (ef := trivComp
    (trivComp (trivComp (trivMap K.1.toPseudofunctor
          (trivComp (trivMap H.1.toPseudofunctor (r g₀)) (r h₀))) (r o))
      (trivComp (trivComp (trivMap K.1.toPseudofunctor (r h₀)) (r o))
        (trivComp (trivMap K.1.toPseudofunctor
           (trivComp (trivMap (S.tensorObj (S.tensorObj F G) H).1.toPseudofunctor (r e₀))
            (r h₀)))
          (r o))))
    (trivComp (r o) (trivComp
      (trivComp
        (trivMap (S.tensorObj (S.tensorObj F (S.tensorObj G H)) K).1.toPseudofunctor (r e₀))
        (r o))
      (trivComp
        (trivMap (S.tensorObj F (S.tensorObj (S.tensorObj G H) K)).1.toPseudofunctor (r e₀))
        (trivComp (trivMap (S.tensorObj (S.tensorObj G H) K).1.toPseudofunctor (r f₀)) (r o))))))
    ?h₁ ?h₂
  all_goals
    repeat' first
      | with_reducible apply IsTriv.whiskerLeft
      | with_reducible apply IsTriv.whiskerRight
      | with_reducible apply IsTriv.comp
      | with_reducible apply IsTriv.inv
      | with_reducible simp only [cellIso_hom]
      | (with_reducible rw [cellApp_assocNat_hom])
        exact isTriv_assocTransNatApp (Q := M) (P := M) (R := M) _ _
      | (with_reducible rw [cellApp_mapComp])
        exact isTriv_hcompComp (Q := M) (P := M) _
          (IsTriv.square (naturality_trivMap (Q := M) (P := M) _ _))
      | (with_reducible rw [hcompComp_hom_app])
        exact isTriv_hcompComp (Q := M) (P := M) _
          (IsTriv.square (naturality_trivMap (Q := M) (P := M) _ _))
      | with_reducible simp only [pentagonator_cellApp]
      | exact IsTriv.id (Q := M)
      | exact IsTriv.associator_hom (Q := M)
      | exact IsTriv.associator_inv (Q := M)
      | exact IsTriv.leftUnitor_hom (Q := M)
      | exact IsTriv.rightUnitor_hom (Q := M)
      | exact IsTriv.leftUnitor_inv (Q := M)
      | exact IsTriv.mapComp_hom (Q := M) (P := M) _
      | exact IsTriv.mapId_hom (Q := M) (P := M) _
      | refine IsTriv.map₂ (Q := M) (P := M) _ (ey := ?_) ?_
      | exact IsTriv.of_iso (Q := M) _ _
      | exact IsTriv.square (Q := M) (naturality_trivMap (Q := M) (P := M) _ _)
      | refine IsTriv.whiskerRight (Q := M) (o := o) (eg := ?_) ?_
      | refine IsTriv.whiskerLeft (Q := M) (o := o) (eg := ?_) ?_
      | refine IsTriv.whiskerLeft (Q := M) (o := e₀) (eg := ?_) ?_
      | refine IsTriv.whiskerLeft (Q := M) (o := h₀) (eg := ?_) ?_
      | refine IsTriv.whiskerRight (Q := M) (o := h₀) (eg := ?_) ?_

set_option backward.isDefEq.respectTransparency false in
/-- The axiom (SM2.i) of composition. -/
theorem unitPrism₂ : (twoUnitors k A).UnitPrism₂ (pentagonator k A) := by
  intro E F G
  refine InducedBicategory.hom₂_ext (Subtype.ext
    (Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_))
  change cellApp k A _ m = cellApp k A _ m
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Iso.symm_inv, TwoUnitors.middleApp, TwoUnitors.leftApp,
    cellApp_comp, cellApp_id, cellApp_whiskerLeft, cellApp_whiskerRight, cellApp_associator_hom,
    cellApp_associator_inv, cellApp_leftUnitor_hom, cellApp_leftUnitor_inv,
    cellApp_tensorHomIso,
    cellApp_tensorIdIso, cellApp_tensorHomIso_inv, cellApp_tensorator_inv,
    Category.assoc, Category.id_comp, Category.comp_id]
  simp only [cellApp_tensorator_hom]
  simp only [cellApp_inv]
  let o := G.1.obj (F.1.obj (E.1.obj m))
  let r : ∀ x : M, 𝟙 x ≅ 𝟙 x := fun x => Iso.refl (𝟙 x)
  let S := tensorAssociator k A
  let I := (tensorUnit k A).unit
  refine IsTriv.eq (eg := ?eg) (ef := trivComp
    (trivComp (trivComp (trivMap G.1.toPseudofunctor (r (F.1.obj (E.1.obj m)))) (r o)) (r o))
    (trivComp (trivMap (S.tensorObj (S.tensorObj I F) G).1.toPseudofunctor (r (E.1.obj m)))
      (trivComp (trivMap G.1.toPseudofunctor (r (F.1.obj (E.1.obj m)))) (r o))))
    ?h₁ ?h₂
  all_goals
    repeat' first
      | with_reducible apply IsTriv.whiskerLeft
      | with_reducible apply IsTriv.whiskerRight
      | with_reducible apply IsTriv.comp
      | with_reducible apply IsTriv.inv
      | with_reducible simp only [cellIso_hom]
      | (with_reducible rw [cellApp_assocNat_hom])
        exact isTriv_assocTransNatApp (Q := M) (P := M) (R := M) _ _
      | (with_reducible rw [cellApp_mapComp])
        exact isTriv_hcompComp (Q := M) (P := M) _
          (IsTriv.square (naturality_trivMap (Q := M) (P := M) _ _))
      | (with_reducible rw [hcompComp_hom_app])
        exact isTriv_hcompComp (Q := M) (P := M) _
          (IsTriv.square (naturality_trivMap (Q := M) (P := M) _ _))
      | with_reducible simp only [pentagonator_cellApp,
          twoUnitors_mu_cellApp, twoUnitors_lambda_cellApp]
      | exact IsTriv.id (Q := M)
      | exact IsTriv.associator_hom (Q := M)
      | exact IsTriv.associator_inv (Q := M)
      | exact IsTriv.leftUnitor_hom (Q := M)
      | exact IsTriv.rightUnitor_hom (Q := M)
      | exact IsTriv.leftUnitor_inv (Q := M)
      | exact IsTriv.mapComp_hom (Q := M) (P := M) _
      | exact IsTriv.mapId_hom (Q := M) (P := M) _
      | refine IsTriv.map₂ (Q := M) (P := M) _ (ey := ?_) ?_
      | exact IsTriv.of_iso (Q := M) _ _
      | exact IsTriv.square (Q := M) (naturality_trivMap (Q := M) (P := M) _ _)
      | refine IsTriv.whiskerRight (Q := M) (o := o) (eg := ?_) ?_
      | refine IsTriv.whiskerLeft (Q := M) (o := o) (eg := ?_) ?_

set_option backward.isDefEq.respectTransparency false in
/-- The axiom (SM2.ii) of composition. -/
theorem unitPrism₃ : (twoUnitors k A).UnitPrism₃ (pentagonator k A) := by
  intro E F G
  refine InducedBicategory.hom₂_ext (Subtype.ext
    (Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_))
  change cellApp k A _ m = cellApp k A _ m
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Iso.symm_inv, TwoUnitors.middleApp, TwoUnitors.rightApp,
    cellApp_comp, cellApp_id, cellApp_whiskerLeft, cellApp_whiskerRight, cellApp_associator_hom,
    cellApp_associator_inv, cellApp_leftUnitor_hom, cellApp_leftUnitor_inv,
    cellApp_tensorHomIso,
    cellApp_tensorHomIso_inv, cellApp_tensorator_inv,
    Category.assoc, Category.id_comp, Category.comp_id]
  simp only [cellApp_tensorator_hom]
  simp only [cellApp_inv]
  let o := G.1.obj (F.1.obj (E.1.obj m))
  let r : ∀ x : M, 𝟙 x ≅ 𝟙 x := fun x => Iso.refl (𝟙 x)
  let S := tensorAssociator k A
  let I := (tensorUnit k A).unit
  refine IsTriv.eq (eg := ?eg) (ef := trivComp
    (trivComp (trivComp (trivMap G.1.toPseudofunctor (r (F.1.obj (E.1.obj m)))) (r o)) (r o))
    (trivComp (trivMap (S.tensorObj (S.tensorObj F I) G).1.toPseudofunctor (r (E.1.obj m)))
      (trivComp (trivMap G.1.toPseudofunctor (r (F.1.obj (E.1.obj m)))) (r o))))
    ?h₁ ?h₂
  all_goals
    repeat' first
      | with_reducible apply IsTriv.whiskerLeft
      | with_reducible apply IsTriv.whiskerRight
      | with_reducible apply IsTriv.comp
      | with_reducible apply IsTriv.inv
      | with_reducible simp only [cellIso_hom]
      | (with_reducible rw [cellApp_assocNat_hom])
        exact isTriv_assocTransNatApp (Q := M) (P := M) (R := M) _ _
      | (with_reducible rw [cellApp_mapComp])
        exact isTriv_hcompComp (Q := M) (P := M) _
          (IsTriv.square (naturality_trivMap (Q := M) (P := M) _ _))
      | (with_reducible rw [hcompComp_hom_app])
        exact isTriv_hcompComp (Q := M) (P := M) _
          (IsTriv.square (naturality_trivMap (Q := M) (P := M) _ _))
      | with_reducible simp only [cellApp_tensorIdIso, pentagonator_cellApp,
          twoUnitors_mu_cellApp, twoUnitors_rho_cellApp]
      | exact IsTriv.id (Q := M)
      | exact IsTriv.associator_hom (Q := M)
      | exact IsTriv.associator_inv (Q := M)
      | exact IsTriv.leftUnitor_hom (Q := M)
      | exact IsTriv.rightUnitor_hom (Q := M)
      | exact IsTriv.leftUnitor_inv (Q := M)
      | exact IsTriv.mapComp_hom (Q := M) (P := M) _
      | exact IsTriv.mapId_hom (Q := M) (P := M) _
      | refine IsTriv.map₂ (Q := M) (P := M) _ (ey := ?_) ?_
      | exact IsTriv.of_iso (Q := M) _ _
      | exact IsTriv.square (Q := M) (naturality_trivMap (Q := M) (P := M) _ _)
      | refine IsTriv.whiskerRight (Q := M) (o := o) (eg := ?_) ?_
      | refine IsTriv.whiskerLeft (Q := M) (o := o) (eg := ?_) ?_

end HigherFusion.LinearModuleEnd
