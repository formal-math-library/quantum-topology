import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Cell
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Trivialised

/-!
# Trivialised components of 2-morphisms of `End_C(M)`

The structural 2-morphisms of composition respect the isomorphisms of their components with
identities.

## Main results

* `HigherFusion.LinearModuleEnd.cellApp_comp` and the like: components of composite 2-morphisms.
* `HigherFusion.isTriv_assocTransNatApp`, `HigherFusion.isTriv_hcompId`,
  `HigherFusion.isTriv_hcompComp`: the structural 2-morphisms.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {P : Type u₁} [Bicategory.{w₁, v₁} P]

/-- The naturality of associativity is trivialised. -/
theorem isTriv_assocTransNatApp {R : Type u₁} [Bicategory.{w₁, v₁} R] (F : R ⥤ᵖ P) (G : P ⥤ᵖ Q)
    {r : R} {f : r ⟶ r} {t : F.obj r ⟶ F.obj r} {z : G.obj (F.obj r) ⟶ G.obj (F.obj r)}
    {ef : f ≅ 𝟙 r} {et : t ≅ 𝟙 (F.obj r)} {ez : z ≅ 𝟙 (G.obj (F.obj r))} :
    IsTriv ((ρ_ (G.map (F.map f ≫ t) ≫ z)).hom ≫ (G.mapComp (F.map f) t).hom ▷ z ≫
        (α_ _ _ _).hom ≫ (λ_ _).inv)
      (trivComp (trivComp (trivMap G (trivComp (trivMap F ef) et)) ez) (Iso.refl _))
      (trivComp (Iso.refl _) (trivComp (trivMap (F.comp G) ef) (trivComp (trivMap G et) ez))) := by
  rw [trivMap_comp]
  exact IsTriv.rightUnitor_hom.comp (((IsTriv.mapComp_hom G).whiskerRight).comp
    (IsTriv.associator_hom.comp IsTriv.leftUnitor_inv))

/-- The unit constraint of composition is trivialised. -/
theorem isTriv_hcompId (G : P ⥤ᵖ Q) (p : P) :
    IsTriv ((ρ_ (G.map (𝟙 p))).hom ≫ (G.mapId p).hom)
      (trivComp (trivMap G (Iso.refl (𝟙 p))) (Iso.refl _)) (Iso.refl _) :=
  IsTriv.rightUnitor_hom.comp (IsTriv.mapId_hom G)

/-- The composition constraint of composition is trivialised. -/
theorem isTriv_hcompComp (G : P ⥤ᵖ Q) {p : P} {x x' : p ⟶ p} {z z' q : G.obj p ⟶ G.obj p}
    {ex : x ≅ 𝟙 p} {ex' : x' ≅ 𝟙 p} {ez : z ≅ 𝟙 _} {ez' : z' ≅ 𝟙 _} {eq : q ≅ 𝟙 _}
    {N : G.map x' ≫ z ⟶ z ≫ q} (hN : IsTriv N (trivComp (trivMap G ex') ez) (trivComp ez eq)) :
    IsTriv ((G.mapComp x x').hom ▷ (z ≫ z') ≫ (α_ _ _ _).hom ≫
        G.map x ◁ ((α_ _ _ _).inv ≫ N ▷ z' ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv)
      (trivComp (trivMap G (trivComp ex ex')) (trivComp ez ez'))
      (trivComp (trivComp (trivMap G ex) ez) (trivComp eq ez')) :=
  (IsTriv.mapComp_hom G).whiskerRight.comp (IsTriv.associator_hom.comp
    ((IsTriv.associator_inv.comp (hN.whiskerRight.comp IsTriv.associator_hom)).whiskerLeft.comp
      IsTriv.associator_inv))

end HigherFusion

namespace HigherFusion.LinearModuleEnd

open ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {X Y Z W : LinearModuleEnd k A}

/-- The component of a composite. -/
theorem cellApp_comp {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) (m : M) :
    cellApp k A (η ≫ θ) m = cellApp k A η m ≫ cellApp k A θ m := rfl

/-- The component of an identity. -/
theorem cellApp_id (f : X ⟶ Y) (m : M) : cellApp k A (𝟙 f) m = 𝟙 (f.hom.trans.app m) := rfl

/-- The component of a left whiskering. -/
theorem cellApp_whiskerLeft (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) (m : M) :
    cellApp k A (f ◁ η) m = f.hom.trans.app m ◁ cellApp k A η m := rfl

/-- The component of a right whiskering. -/
theorem cellApp_whiskerRight {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) (m : M) :
    cellApp k A (η ▷ h) m = cellApp k A η m ▷ h.hom.trans.app m := rfl

/-- The component of an associator. -/
theorem cellApp_associator_hom (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (m : M) :
    cellApp k A (α_ f g h).hom m =
      (α_ (f.hom.trans.app m) (g.hom.trans.app m) (h.hom.trans.app m)).hom := rfl

/-- The component of an inverse associator. -/
theorem cellApp_associator_inv (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (m : M) :
    cellApp k A (α_ f g h).inv m =
      (α_ (f.hom.trans.app m) (g.hom.trans.app m) (h.hom.trans.app m)).inv := rfl

/-- The component of a left unitor. -/
theorem cellApp_leftUnitor_hom (f : X ⟶ Y) (m : M) :
    cellApp k A (λ_ f).hom m = (λ_ (f.hom.trans.app m)).hom := rfl

/-- The component of an inverse left unitor. -/
theorem cellApp_leftUnitor_inv (f : X ⟶ Y) (m : M) :
    cellApp k A (λ_ f).inv m = (λ_ (f.hom.trans.app m)).inv := rfl

/-- The component of a right unitor. -/
theorem cellApp_rightUnitor_hom (f : X ⟶ Y) (m : M) :
    cellApp k A (ρ_ f).hom m = (ρ_ (f.hom.trans.app m)).hom := rfl

/-- The component of an inverse right unitor. -/
theorem cellApp_rightUnitor_inv (f : X ⟶ Y) (m : M) :
    cellApp k A (ρ_ f).inv m = (ρ_ (f.hom.trans.app m)).inv := rfl

/-- The component of a tensor of two 2-morphisms. -/
theorem cellApp_tensorHomIso {X' Y' : LinearModuleEnd k A} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    (e : f ≅ f') (e' : g ≅ g') (m : M) :
    cellApp k A ((tensorAssociator k A).tensorHomIso e e').hom m =
      Y.1.map₂ (cellApp k A e.hom m) ▷ g.hom.trans.app (X'.1.obj m) ≫
        Y.1.map (f'.hom.trans.app m) ◁ cellApp k A e'.hom (X'.1.obj m) := rfl

/-- The component of a comparison of tensors of composites. -/
theorem cellApp_tensorator_inv {X' Y' : LinearModuleEnd k A} {X'' Y'' : LinearModuleEnd k A}
    (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') (m : M) :
    cellApp k A (tensorator (tensorAssociator k A).tensor f f' g g').inv m =
      (hcompComp f.hom.trans f'.hom.trans g.hom.trans g'.hom.trans).hom.as.app m := rfl

/-- The component of a comparison of tensors of identities. -/
theorem cellApp_tensorIdIso (X Y : LinearModuleEnd k A) (m : M) :
    cellApp k A ((tensorAssociator k A).tensorIdIso X Y).hom m =
      (ρ_ (Y.1.map (𝟙 (X.1.obj m)))).hom ≫ (Y.1.mapId (X.1.obj m)).hom :=
  hcompId_hom_app X.1.toPseudofunctor Y.1.toPseudofunctor m

/-- The component of the associativity square. -/
theorem cellApp_assocNat_hom {X' Y' Z' : LinearModuleEnd k A} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') (m : M) :
    cellApp k A ((tensorAssociator k A).assocNat f g h).hom m =
      (ρ_ (Z.1.map (Y.1.map (f.hom.trans.app m) ≫ g.hom.trans.app (X'.1.obj m)) ≫
          h.hom.trans.app (Y'.1.obj (X'.1.obj m)))).hom ≫
        (Z.1.mapComp (Y.1.map (f.hom.trans.app m)) (g.hom.trans.app (X'.1.obj m))).hom ▷
          h.hom.trans.app (Y'.1.obj (X'.1.obj m)) ≫
        (α_ _ _ _).hom ≫ (λ_ _).inv := rfl

/-- The component of the inverse of an isomorphism. -/
theorem cellApp_inv {f g : X ⟶ Y} (η : f ≅ g) (m : M) :
    cellApp k A η.inv m = (cellIso k A η m).inv := rfl

/-- The component of an isomorphism. -/
theorem cellIso_hom {f g : X ⟶ Y} (η : f ≅ g) (m : M) :
    (cellIso k A η m).hom = cellApp k A η.hom m := rfl

/-- The component of a tensor of two inverse 2-morphisms. -/
theorem cellApp_tensorHomIso_inv {X' Y' : LinearModuleEnd k A} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    (e : f ≅ f') (e' : g ≅ g') (m : M) :
    cellApp k A ((tensorAssociator k A).tensorHomIso e e').inv m =
      Y.1.map₂ (cellApp k A e.inv m) ▷ g'.hom.trans.app (X'.1.obj m) ≫
        Y.1.map (f.hom.trans.app m) ◁ cellApp k A e'.inv (X'.1.obj m) := rfl

/-- The component of a comparison of composites of tensors. -/
theorem cellApp_tensorator_hom {X' Y' : LinearModuleEnd k A} {X'' Y'' : LinearModuleEnd k A}
    (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') (m : M) :
    cellApp k A (tensorator (tensorAssociator k A).tensor f f' g g').hom m =
      (cellIso k A ((tensorAssociator k A).tensor.mapComp (f ×ₘ g) (f' ×ₘ g')) m).inv := rfl

/-- The component of the composition constraint. -/
theorem cellApp_mapComp {X' Y' : LinearModuleEnd k A} {X'' Y'' : LinearModuleEnd k A}
    (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') (m : M) :
    cellApp k A ((tensorAssociator k A).tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom m =
      (Y.1.mapComp (f.hom.trans.app m) (f'.hom.trans.app m)).hom ▷
          (g.hom.trans.app (X''.1.obj m) ≫ g'.hom.trans.app (X''.1.obj m)) ≫ (α_ _ _ _).hom ≫
        Y.1.map (f.hom.trans.app m) ◁ ((α_ _ _ _).inv ≫
          (g.hom.trans.naturality (f'.hom.trans.app m)).hom ▷ g'.hom.trans.app (X''.1.obj m) ≫
            (α_ _ _ _).hom) ≫ (α_ _ _ _).inv :=
  hcompComp_hom_app f.hom.trans f'.hom.trans g.hom.trans g'.hom.trans m

end HigherFusion.LinearModuleEnd
