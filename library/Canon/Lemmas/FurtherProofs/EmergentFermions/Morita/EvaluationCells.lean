/-
The cells of the action of endofunctors by evaluation are natural.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationUnits

/-!
# The cells of the evaluation action

The pentagonator and the two triangles of the evaluation action compare composites of identities.
They are natural because both sides of each square rebracket a horizontal composite.

* `FurtherProofs.EmergentFermions.isUnitSquare_actNat`: the action of an endofunctor on a unit
  square.
* `FurtherProofs.EmergentFermions.evalPentagon_naturality`,
  `FurtherProofs.EmergentFermions.evalLambda_naturality`,
  `FurtherProofs.EmergentFermions.evalMu_naturality`: the cells are modifications.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open HigherFusion.LinearModuleEnd (cellApp)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {X X' Y Y' : LinearModuleEnd k A} {m m' n n' : M}

/-- The naturality of associativity is a unit square along the rebracketing. -/
theorem isUnitSquare_assocNat (f : X ⟶ X') (g : Y ⟶ Y') (x : m ⟶ m') :
    IsUnitSquare ((evalData k A).assocNat f g x).hom
      ((α_ _ _ _).inv ≫ (X.1.mapComp (Y.1.map x) (g.hom.trans.app m')).inv ▷
        f.hom.trans.app (Y'.1.obj m')) (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _)) :=
  IsUnitSquare.mk _

/-- The naturality of the unit is a unit square along the unitor. -/
theorem isUnitSquare_unitNat (x : m ⟶ m') :
    IsUnitSquare ((evalData k A).unitNat x).hom (ρ_ x).hom (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _)) :=
  IsUnitSquare.mk _

/-- The value of the action at two squares. -/
theorem evalComp_actNat {u : X ⟶ X'} {u' : Y ⟶ Y'} {f : X ⟶ Y} {f' : X' ⟶ Y'} {x : m ⟶ m'}
    {x' : n ⟶ n'} {g : m ⟶ n} {g' : m' ⟶ n'} (σ : u ≫ f' ≅ f ≫ u') (τ : x ≫ g' ≅ g ≫ x') :
    (evalComp k A (u ×ₘ x) (f' ×ₘ g')).hom ≫ ((evalData k A).actNat σ τ).hom =
      (X.1.map₂ τ.hom ▷ (u ≫ f').hom.trans.app n' ≫ X.1.map (g ≫ x') ◁ cellApp k A σ.hom n') ≫
        (evalComp k A (f ×ₘ g) (u' ×ₘ x')).hom :=
  Iso.hom_inv_id_assoc (evalComp k A (u ×ₘ x) (f' ×ₘ g'))
    (((evalData k A).actHomIso σ τ).hom ≫ (evalComp k A (f ×ₘ g) (u' ×ₘ x')).hom)

/-- An endofunctor acts on unit squares. -/
theorem isUnitSquare_actNat (f : X ⟶ X') {u w : m ⟶ n} {t : m ⟶ m} {t' : n ⟶ n}
    {τ : u ≫ t' ≅ t ≫ w} {κ : u ⟶ w} {e : t ≅ 𝟙 m} {e' : t' ≅ 𝟙 n}
    (h : IsUnitSquare τ.hom κ e e') :
    IsUnitSquare ((evalData k A).actNat (idNat f) τ).hom (X.1.map₂ κ ▷ f.hom.trans.app n)
      (trivComp (trivMap X.1.toPseudofunctor e) (Iso.refl (𝟙 _)))
      (trivComp (trivMap X'.1.toPseudofunctor e') (Iso.refl (𝟙 _))) :=
  (isUnitSquare_tensor_right f.hom.trans h (evalComp_actNat k A (idNat f) τ)).congr rfl
    (congrArg (_ ≫ ·) (Category.comp_id _).symm) (congrArg (_ ≫ ·) (Category.comp_id _).symm)

/-- The image of an identity is trivialised by the unit constraint. -/
theorem evalTriv_hom (F : LinearModuleEnd k A) (m : M) :
    (whiskerRightIso (F.1.mapId m) (𝟙 _) ≪≫ λ_ _ ≪≫ Iso.refl (𝟙 (F.1.obj m))).hom =
      (evalTriv k A F m).hom := by
  have h : (F.1.mapId m).hom = F.1.map₂ (𝟙 (𝟙 m)) ≫ (F.1.mapId m).hom := by
    rw [F.1.map₂_id, Category.id_comp]
  exact congrArg (fun η => η ▷ 𝟙 _ ≫ (λ_ _).hom ≫ 𝟙 _) h

/-- The pentagonator of the evaluation action is natural. -/
theorem evalPentagon_naturality {E F G E' F' G' : LinearModuleEnd k A} (f : E ⟶ E') (g : F ⟶ F')
    (h : G ⟶ G') (x : m ⟶ m') :
    (evalData k A).actHom ((OppEnd.monoidal k A).tensorHom
        ((OppEnd.monoidal k A).tensorHom f g) h) x ◁ (evalPentagon k A E' F' G' m').hom ≫
        ((evalData k A).pentagonTargetNat f g h x).hom =
      ((evalData k A).pentagonSourceNat f g h x).hom ≫ (evalPentagon k A E F G m).hom ▷
        (evalData k A).actHom f ((evalData k A).actHom g ((evalData k A).actHom h x)) := by
  let T := OppEnd.monoidal k A
  let D := evalData k A
  have hL := (isUnitSquare_tensor_left (T.tensorHom (T.tensorHom f g) h).hom.trans
    (IsUnitSquare.refl (E.1.map (F.1.map (G.1.map x)))) (OppEnd.cellApp_assocNat k A f g h m')
    (n := (D.actNat (T.assocNat f g h) (idNat x)).hom)
    (evalComp_actNat k A (T.assocNat f g h) (idNat x))).congr rfl
    (evalTriv_hom k A (T.tensorObj (T.tensorObj E F) G) m)
    (evalTriv_hom k A (T.tensorObj (T.tensorObj E' F') G') m')
  refine IsUnitSquare.natural ((hL.paste ((isUnitSquare_assocNat k A f (T.tensorHom g h) x).paste
      (isUnitSquare_actNat k A f (isUnitSquare_assocNat k A g h x)))).congr (κ₁ := _) ?_ rfl rfl)
    ((isUnitSquare_assocNat k A (T.tensorHom f g) h x).paste
      (isUnitSquare_assocNat k A f g (D.actHom h x)))
  exact OppEnd.pentagon_rebracket_inv F.1.toPseudofunctor E.1.toPseudofunctor (G.1.map x)
    (h.hom.trans.app m') (g.hom.trans.app (G'.1.obj m')) (f.hom.trans.app (F'.1.obj (G'.1.obj m')))

/-- The left triangle of the evaluation action is natural. -/
theorem evalLambda_naturality {F F' : LinearModuleEnd k A} (f : F ⟶ F') (x : m ⟶ m') :
    (evalData k A).actHom ((OppEnd.monoidal k A).tensorHom
        (𝟙 (OppEnd.monoidal k A).tensorUnit.unit) f) x ◁ (evalLambda k A F' m').hom ≫
        (pasteNat ((evalData k A).assocNat (𝟙 (OppEnd.monoidal k A).tensorUnit.unit) f x)
          ((evalData k A).unitNat ((evalData k A).actHom f x))).hom =
      ((evalData k A).actNat ((OppEnd.monoidal k A).tensorUnit.lNat f) (idNat x)).hom ≫
        (evalLambda k A F m).hom ▷ (evalData k A).actHom f x := by
  let T := OppEnd.monoidal k A
  let D := evalData k A
  have hL := (isUnitSquare_tensor_left (T.tensorHom (𝟙 T.tensorUnit.unit) f).hom.trans
    (IsUnitSquare.refl (F.1.map x)) (OppEnd.cellApp_lNat k A f m')
    (n := (D.actNat (T.tensorUnit.lNat f) (idNat x)).hom)
    (evalComp_actNat k A (T.tensorUnit.lNat f) (idNat x))).congr rfl
    (evalTriv_hom k A (T.tensorObj T.tensorUnit.unit F) m)
    (evalTriv_hom k A (T.tensorObj T.tensorUnit.unit F') m')
  refine IsUnitSquare.natural (hL.congr (κ₁ := _) ?_ rfl rfl)
    ((isUnitSquare_assocNat k A (𝟙 T.tensorUnit.unit) f x).paste
      (isUnitSquare_unitNat k A (D.actHom f x)))
  exact OppEnd.left_rebracket_inv (F.1.map x) (f.hom.trans.app m')

/-- The middle triangle of the evaluation action is natural. -/
theorem evalMu_naturality {F F' : LinearModuleEnd k A} (f : F ⟶ F') (x : m ⟶ m') :
    (evalData k A).actHom ((OppEnd.monoidal k A).tensorHom f
        (𝟙 (OppEnd.monoidal k A).tensorUnit.unit)) x ◁ (evalMu k A F' m').hom ≫
        (pasteNat ((evalData k A).assocNat f (𝟙 (OppEnd.monoidal k A).tensorUnit.unit) x)
          ((evalData k A).actNat (idNat f) ((evalData k A).unitNat x))).hom =
      ((evalData k A).actNat ((OppEnd.monoidal k A).tensorUnit.rNat f) (idNat x)).hom ≫
        (evalMu k A F m).hom ▷ (evalData k A).actHom f x := by
  let T := OppEnd.monoidal k A
  let D := evalData k A
  have hL := (isUnitSquare_tensor_left (T.tensorHom f (𝟙 T.tensorUnit.unit)).hom.trans
    (IsUnitSquare.refl (F.1.map x)) (OppEnd.cellApp_rNat k A f m')
    (n := (D.actNat (T.tensorUnit.rNat f) (idNat x)).hom)
    (evalComp_actNat k A (T.tensorUnit.rNat f) (idNat x))).congr rfl
    (evalTriv_hom k A (T.tensorObj F T.tensorUnit.unit) m)
    (evalTriv_hom k A (T.tensorObj F' T.tensorUnit.unit) m')
  refine IsUnitSquare.natural (hL.congr (κ₁ := _) ?_ rfl rfl)
    ((isUnitSquare_assocNat k A f (𝟙 T.tensorUnit.unit) x).paste
      (isUnitSquare_actNat k A f (isUnitSquare_unitNat k A x)))
  exact OppEnd.middle_rebracket_inv F.1.toPseudofunctor x (f.hom.trans.app m')

end FurtherProofs.EmergentFermions

end
