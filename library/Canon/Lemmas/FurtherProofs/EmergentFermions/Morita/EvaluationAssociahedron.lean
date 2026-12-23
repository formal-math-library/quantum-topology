/-
The associahedron of the action of endofunctors by evaluation.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationUnits

/-!
# The associahedron of the evaluation action

Every 2-morphism in the associahedron of the evaluation action respects the isomorphisms of its
source and target with an identity, so both sides of the axiom are equal.

* `FurtherProofs.EmergentFermions.isTriv_mergeHom`: the naturality of associativity respects them.
* `FurtherProofs.EmergentFermions.cellApp_pentagonator`: the pentagonator of the tensor product of
  endofunctors is that of the action, component by component.
* `FurtherProofs.EmergentFermions.evalData_associahedron`: the axiom.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- The comparison of the images of trivialised 1-morphisms is trivialised. -/
theorem isTriv_mergeHom {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
    {E : Type u₃} [Bicategory.{w₃, v₃} E] (F : D ⥤ᵖ E) (G : B ⥤ᵖ D) {b : B} {x : b ⟶ b}
    {t : G.obj b ⟶ G.obj b} {z : F.obj (G.obj b) ⟶ F.obj (G.obj b)} {ex : x ≅ 𝟙 b} {et : t ≅ 𝟙 _}
    {ez : z ≅ 𝟙 _} :
    IsTriv (mergeHom F (G.map x) t z)
      (trivComp (trivComp (trivMap (G.comp F) ex) (trivComp (trivMap F et) ez)) (Iso.refl _))
      (trivComp (Iso.refl _) (trivComp (trivMap F (trivComp (trivMap G ex) et)) ez)) := by
  rw [trivMap_comp]
  exact IsTriv.rightUnitor_hom.comp ((IsTriv.associator_inv.comp
    (IsTriv.mapComp_hom F).inv.whiskerRight).comp IsTriv.leftUnitor_inv)

open HigherFusion.LinearModuleEnd (cellApp)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {X X' X'' Y Y' : LinearModuleEnd k A} {m m' m'' : M}

/-- The value of the action at two 2-morphisms. -/
theorem evalData_actHomIso_hom {f f' : X ⟶ X'} {x x' : m ⟶ m'} (e : f ≅ f') (e' : x ≅ x') :
    ((evalData k A).actHomIso e e').hom = X.1.map₂ e'.hom ▷ f.hom.trans.app m' ≫
      X.1.map x' ◁ cellApp k A e.hom m' := rfl

/-- The unit constraint of the action. -/
theorem evalData_actIdIso_hom : ((evalData k A).actIdIso X m).hom =
    (ρ_ (X.1.map (𝟙 m))).hom ≫ (X.1.mapId m).hom := rfl

/-- The composition constraint of the action. -/
theorem evalData_mapComp_hom (f : X ⟶ X') (f' : X' ⟶ X'') (x : m ⟶ m') (x' : m' ⟶ m'') :
    ((evalData k A).act.mapComp (f ×ₘ x) (f' ×ₘ x')).hom =
      (X.1.mapComp x x').hom ▷ _ ≫ (α_ _ _ _).hom ≫ X.1.map x ◁
        ((α_ _ _ _).inv ≫ (f.hom.trans.naturality x').hom ▷ f'.hom.trans.app m'' ≫
          (α_ _ _ _).hom) ≫ (α_ _ _ _).inv := rfl

/-- The naturality of the associativity of the action. -/
theorem evalData_assocNat_hom (f : X ⟶ X') (g : Y ⟶ Y') (x : m ⟶ m') :
    ((evalData k A).assocNat f g x).hom = mergeHom X.1.toPseudofunctor (Y.1.map x)
      (g.hom.trans.app m') (f.hom.trans.app (Y'.1.obj m')) := rfl

/-- The component of a comparison of tensors of identities. -/
theorem cellApp_tensorIdIso (m : M) :
    cellApp k A ((OppEnd.monoidal k A).tensorIdIso X Y).hom m =
      (ρ_ (X.1.map (𝟙 (Y.1.obj m)))).hom ≫ (X.1.mapId (Y.1.obj m)).hom :=
  OppEnd.cellApp_tensorIdIso k A X Y m

/-- The components of the pentagonator of the tensor product are those of the action. -/
theorem cellApp_pentagonator (E F G H : LinearModuleEnd k A) (m : M) :
    cellApp k A ((OppEnd.monoidal k A).pentagonator.app E F G H).hom m =
      (evalPentagon k A E F G (H.1.obj m)).hom :=
  OppEnd.pentagonator_cellApp k A E F G H m

set_option backward.isDefEq.respectTransparency false in
-- The components have large types, which unification unfolds at each of some two hundred steps.
set_option maxHeartbeats 400000 in
/-- The associahedron axiom. -/
theorem evalData_associahedron : (evalData k A).Associahedron (evalPentagon k A) := by
  intro E F G H n
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv, ActionData.actIso3,
    ActionData.actComp, evalData_actHomIso_hom, evalData_actIdIso_hom, Category.assoc,
    Category.id_comp, Category.comp_id, id_whiskerRight]
  let c₀ := H.1.obj n
  let b₀ := G.1.obj c₀
  let a₀ := F.1.obj b₀
  let o := E.1.obj a₀
  let r : ∀ x : M, 𝟙 x ≅ 𝟙 x := fun x => Iso.refl (𝟙 x)
  let S := OppEnd.tensorAssociator k A
  refine IsTriv.eq (eg := ?eg) (ef := trivComp
    (trivComp
      (trivComp (trivMap (S.tensorObj (S.tensorObj (S.tensorObj E F) G) H).1.toPseudofunctor (r n))
        (trivComp (trivMap (S.tensorObj (S.tensorObj E F) G).1.toPseudofunctor (r c₀)) (r o)))
      (trivComp
        (trivComp (trivMap (S.tensorObj (S.tensorObj E (S.tensorObj F G)) H).1.toPseudofunctor
          (r n)) (r o))
        (trivComp (trivMap (S.tensorObj E (S.tensorObj (S.tensorObj F G) H)).1.toPseudofunctor
          (r n)) (trivComp (trivMap E.1.toPseudofunctor (r a₀)) (r o)))))
    (trivComp (r o) (trivComp
      (trivComp (trivMap E.1.toPseudofunctor (r a₀)) (r o))
      (trivComp (trivMap E.1.toPseudofunctor
        (trivComp (trivMap F.1.toPseudofunctor (r b₀)) (r a₀))) (r o)))))
    ?h₁ ?h₂
  all_goals
    repeat' first
      | with_reducible apply IsTriv.whiskerLeft
      | with_reducible apply IsTriv.whiskerRight
      | with_reducible apply IsTriv.comp
      | with_reducible apply IsTriv.inv
      | with_reducible simp only [cellApp_pentagonator, evalPentagon]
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
      | refine IsTriv.whiskerLeft (Q := M) (o := a₀) (eg := ?_) ?_
      | refine IsTriv.whiskerRight (Q := M) (o := a₀) (eg := ?_) ?_
      | refine IsTriv.whiskerLeft (Q := M) (o := n) (eg := ?_) ?_

end FurtherProofs.EmergentFermions

end
