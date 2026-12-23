/-
The unit equations of the action of endofunctors by evaluation.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationAssociahedron

/-!
# The unit equations of the evaluation action

Every 2-morphism in the two unit equations of the evaluation action respects the isomorphisms of its
source and target with an identity.

* `FurtherProofs.EmergentFermions.cellApp_mu`: the middle 2-unitor of the tensor product of
  endofunctors is that of the action, component by component.
* `FurtherProofs.EmergentFermions.evalData_unitPrism₂`,
  `FurtherProofs.EmergentFermions.evalData_unitPrism₃`: the axioms.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open HigherFusion.LinearModuleEnd (cellApp cellApp_inv cellIso_hom)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The value of the action at two inverse 2-morphisms. -/
theorem evalData_actHomIso_inv {X X' : LinearModuleEnd k A} {m m' : M} {f f' : X ⟶ X'}
    {x x' : m ⟶ m'} (e : f ≅ f') (e' : x ≅ x') :
    ((evalData k A).actHomIso e e').inv = X.1.map₂ e'.inv ▷ f'.hom.trans.app m' ≫
      X.1.map x ◁ cellApp k A e.inv m' := rfl

/-- The components of the middle 2-unitor of the tensor product are those of the action. -/
theorem cellApp_mu (E F : LinearModuleEnd k A) (m : M) :
    cellApp k A ((OppEnd.monoidal k A).twoUnitors.mu E F).hom m =
      (evalMu k A E (F.1.obj m)).hom :=
  OppEnd.twoUnitors_mu_cellApp k A E F m

/-- The components of the right 2-unitor of the tensor product compare trivialisations. -/
theorem cellApp_rho (E F : LinearModuleEnd k A) (m : M) :
    cellApp k A ((OppEnd.monoidal k A).twoUnitors.rho E F).hom m =
      (Iso.refl (𝟙 (E.1.obj (F.1.obj m))) ≪≫
        (trivComp (Iso.refl (𝟙 _)) (evalTriv k A E (F.1.obj m))).symm).hom :=
  OppEnd.twoUnitors_rho_cellApp k A E F m

set_option backward.isDefEq.respectTransparency false in
/-- The first unit equation. -/
theorem evalData_unitPrism₂ :
    (evalData k A).UnitPrism₂ (evalPentagon k A) (evalLambda k A) (evalMu k A) := by
  intro E F n
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv,
    TwoUnitors.middleApp, ActionData.actComp, evalData_actHomIso_hom, evalData_actHomIso_inv,
    evalData_actIdIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight]
  let f₀ := F.1.obj n
  let o := E.1.obj f₀
  let r : ∀ x : M, 𝟙 x ≅ 𝟙 x := fun x => Iso.refl (𝟙 x)
  let S := OppEnd.tensorAssociator k A
  let I := (OppEnd.tensorUnit k A).unit
  refine IsTriv.eq (eg := ?eg) (ef := trivComp
    (trivComp (trivComp (trivMap (S.tensorObj (S.tensorObj E I) F).1.toPseudofunctor
      (r n)) (r o)) (r o))
    (trivComp (trivMap E.1.toPseudofunctor
      (trivComp (trivMap (S.tensorObj I F).1.toPseudofunctor (r n)) (r f₀))) (r o)))
    ?h₁ ?h₂
  all_goals
    repeat' first
      | with_reducible apply IsTriv.whiskerLeft
      | with_reducible apply IsTriv.whiskerRight
      | with_reducible apply IsTriv.comp
      | with_reducible apply IsTriv.inv
      | with_reducible simp only [cellApp_inv]
      | with_reducible simp only [cellIso_hom]
      | with_reducible simp only [evalPentagon, evalLambda, evalMu, cellApp_mu]
      | (with_reducible rw [evalData_mapComp_hom])
        exact isTriv_hcompComp (Q := M) (P := M) _
          (IsTriv.square (naturality_trivMap (Q := M) (P := M) _ _))
      | (with_reducible rw [evalData_assocNat_hom])
        exact isTriv_mergeHom (D := M) (E := M) (B := M) _ _
      | exact IsTriv.associator_hom (Q := M)
      | exact IsTriv.id (Q := M)
      | exact IsTriv.associator_inv (Q := M)
      | exact IsTriv.leftUnitor_hom (Q := M)
      | exact IsTriv.rightUnitor_hom (Q := M)
      | exact IsTriv.mapId_hom (Q := M) (P := M) _
      | refine IsTriv.map₂ (Q := M) (P := M) _ (ey := ?_) ?_
      | exact IsTriv.of_iso (Q := M) _ _
      | refine IsTriv.whiskerRight (Q := M) (o := o) (eg := ?_) ?_
      | refine IsTriv.whiskerLeft (Q := M) (o := o) (eg := ?_) ?_
      | refine IsTriv.whiskerLeft (Q := M) (o := f₀) (eg := ?_) ?_
      | refine IsTriv.whiskerRight (Q := M) (o := f₀) (eg := ?_) ?_
      | refine IsTriv.whiskerLeft (Q := M) (o := n) (eg := ?_) ?_
      | refine IsTriv.whiskerRight (Q := M) (o := n) (eg := ?_) ?_

set_option backward.isDefEq.respectTransparency false in
/-- The second unit equation. -/
theorem evalData_unitPrism₃ :
    (evalData k A).UnitPrism₃ (evalPentagon k A) (evalMu k A) := by
  intro E F n
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv,
    TwoUnitors.rightApp, ActionData.actComp, evalData_actHomIso_hom, evalData_actHomIso_inv,
    Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight]
  let f₀ := F.1.obj n
  let o := E.1.obj f₀
  let r : ∀ x : M, 𝟙 x ≅ 𝟙 x := fun x => Iso.refl (𝟙 x)
  let S := OppEnd.tensorAssociator k A
  let I := (OppEnd.tensorUnit k A).unit
  refine IsTriv.eq (eg := ?eg) (ef := trivComp
    (trivComp (trivComp (trivMap (S.tensorObj (S.tensorObj E F) I).1.toPseudofunctor
      (r n)) (r o)) (r o))
    (trivComp (trivMap E.1.toPseudofunctor
      (trivComp (trivMap (S.tensorObj F I).1.toPseudofunctor (r n)) (r f₀))) (r o)))
    ?h₁ ?h₂
  all_goals
    repeat' first
      | with_reducible apply IsTriv.whiskerLeft
      | with_reducible apply IsTriv.whiskerRight
      | with_reducible apply IsTriv.comp
      | with_reducible apply IsTriv.inv
      | with_reducible simp only [cellApp_inv]
      | with_reducible simp only [cellIso_hom]
      | with_reducible simp only [evalPentagon, evalMu, cellApp_rho]
      | (with_reducible rw [evalData_mapComp_hom])
        exact isTriv_hcompComp (Q := M) (P := M) _
          (IsTriv.square (naturality_trivMap (Q := M) (P := M) _ _))
      | (with_reducible rw [evalData_assocNat_hom])
        exact isTriv_mergeHom (D := M) (E := M) (B := M) _ _
      | (with_reducible rw [cellApp_tensorIdIso])
        exact isTriv_hcompId (Q := M) (P := M) _ _
      | exact IsTriv.associator_hom (Q := M)
      | exact IsTriv.id (Q := M)
      | exact IsTriv.associator_inv (Q := M)
      | exact IsTriv.leftUnitor_hom (Q := M)
      | exact IsTriv.rightUnitor_hom (Q := M)
      | exact IsTriv.mapId_hom (Q := M) (P := M) _
      | refine IsTriv.map₂ (Q := M) (P := M) _ (ey := ?_) ?_
      | exact IsTriv.of_iso (Q := M) _ _
      | refine IsTriv.whiskerRight (Q := M) (o := o) (eg := ?_) ?_
      | refine IsTriv.whiskerLeft (Q := M) (o := o) (eg := ?_) ?_
      | refine IsTriv.whiskerLeft (Q := M) (o := f₀) (eg := ?_) ?_
      | refine IsTriv.whiskerRight (Q := M) (o := f₀) (eg := ?_) ?_
      | refine IsTriv.whiskerLeft (Q := M) (o := n) (eg := ?_) ?_
      | refine IsTriv.whiskerRight (Q := M) (o := n) (eg := ?_) ?_

end FurtherProofs.EmergentFermions

end
