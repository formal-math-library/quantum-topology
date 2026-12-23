import Canon.HigherFusion.FusionTwo.ModuleComposite
import Canon.Lemmas.HigherFusion.FusionTwo.Module.CompositeAssoc
import Canon.Lemmas.HigherFusion.FusionTwo.Module.WhiskerModifications

/-!
# The cells of composites with identity module 2-functors

The cells of a composite of a module 2-functor with an identity correspond to its own under the
isomorphisms between the 1-morphisms `χ`.

## Main results

* `HigherFusion.ModuleTwoFunctor.compω_id_left`, `HigherFusion.ModuleTwoFunctor.compω_id_right`,
  and the same for `γ` and for the squares of `χ`.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

namespace UnitorOmega

variable {Q : Type u₃} [Bicategory.{w₃, v₃} Q] {o₀ o₁ o₂ n₁ n₂ : Q}

/-- The exchanges behind the cell `ω` of a composite with an identity on the left. -/
theorem core_left {k : o₀ ⟶ o₁} {x₀ : o₁ ⟶ o₁} {xa : o₂ ⟶ o₂} {z : o₁ ⟶ o₂} {A : o₀ ⟶ n₁}
    {B R : n₁ ⟶ n₂} {L : n₂ ⟶ o₂} {J : n₂ ⟶ n₂} {w : o₂ ⟶ o₂} (i₀ : x₀ ≅ 𝟙 o₁) (ia : xa ≅ 𝟙 o₂)
    (g : k ≫ z ⟶ A ≫ B ≫ L) (P : 𝟙 o₂ ⟶ w) (n : L ≫ w ⟶ J ≫ L) (m : B ≫ J ⟶ R) (eb : R ⟶ B)
    (j₀ : 𝟙 n₂ ⟶ J) (hN : L ◁ P ≫ n = (ρ_ L).hom ≫ (λ_ L).inv ≫ j₀ ▷ L)
    (hM : B ◁ j₀ ≫ m ≫ eb = (ρ_ B).hom) :
    𝟙 ((k ≫ x₀) ≫ z) ⊗≫ k ◁ (i₀.hom ▷ z ⊗≫ z ◁ P ⊗≫ (z ≫ w) ◁ ia.inv) ⊗≫
        g ▷ (w ≫ xa) ⊗≫ (A ≫ B) ◁ n ▷ xa ⊗≫ A ◁ m ▷ (L ≫ xa) ⊗≫
        A ◁ eb ▷ (L ≫ xa) ⊗≫ (A ≫ B ≫ L) ◁ ia.hom ⊗≫ 𝟙 (A ≫ B ≫ L) =
      𝟙 _ ⊗≫ k ◁ i₀.hom ▷ z ⊗≫ g ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ k ◁ (i₀.hom ▷ z ⊗≫ z ◁ P) ⊗≫ ((k ≫ z ≫ w) ◁ ia.inv ≫
          (𝟙 _ ⊗≫ g ▷ w ⊗≫ (A ≫ B) ◁ n ⊗≫ A ◁ (m ≫ eb) ▷ L ⊗≫ 𝟙 (A ≫ B ≫ L)) ▷ xa) ⊗≫
          (A ≫ B ≫ L) ◁ ia.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ k ◁ (i₀.hom ▷ z ⊗≫ z ◁ P) ⊗≫
          g ▷ w ⊗≫ (A ≫ B) ◁ n ⊗≫ A ◁ (m ≫ eb) ▷ L ⊗≫
          (A ≫ B ≫ L) ◁ (ia.inv ≫ ia.hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ k ◁ i₀.hom ▷ z ⊗≫ ((k ≫ z) ◁ P ≫ g ▷ w) ⊗≫ (A ≫ B) ◁ n ⊗≫
          A ◁ (m ≫ eb) ▷ L ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ k ◁ i₀.hom ▷ z ⊗≫ g ⊗≫ (A ≫ B) ◁ (L ◁ P ≫ n) ⊗≫ A ◁ (m ≫ eb) ▷ L ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ k ◁ i₀.hom ▷ z ⊗≫ g ⊗≫ A ◁ (B ◁ j₀ ≫ m ≫ eb) ▷ L ⊗≫ 𝟙 _ := by
      rw [hN]; bicategory
    _ = _ := by
      rw [hM]; bicategory

/-- The exchanges behind the cell `ω` of a composite with an identity on the right. -/
theorem core_right {k : o₀ ⟶ o₁} {z : o₁ ⟶ o₂} {A : o₀ ⟶ n₁} {B R : n₁ ⟶ n₂} {L : n₂ ⟶ o₂}
    {J : n₁ ⟶ n₁} (g : k ≫ z ⟶ A ≫ B ≫ L) (ι : J ≅ 𝟙 n₁) (m : J ≫ B ⟶ R) (eb : R ⟶ B)
    (hM : m ≫ eb = ι.hom ▷ B ≫ (λ_ B).hom) :
    𝟙 ((𝟙 o₀ ≫ k) ≫ z) ⊗≫ 𝟙 o₀ ◁ g ⊗≫
        ((λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ (ι.inv ≫ (ρ_ J).inv)) ▷ (B ≫ L) ⊗≫
        (A ≫ J) ◁ ((λ_ B).hom ≫ (ρ_ B).inv) ▷ L ⊗≫ A ◁ m ▷ (𝟙 n₂ ≫ L) ⊗≫
        A ◁ eb ▷ L ⊗≫ 𝟙 (A ≫ B ≫ L) =
      𝟙 _ ⊗≫ g ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ g ⊗≫ A ◁ (ι.inv ▷ B ≫ (m ≫ eb)) ▷ L ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ g ⊗≫ A ◁ ((ι.inv ≫ ι.hom) ▷ B ≫ (λ_ B).hom) ▷ L ⊗≫ 𝟙 _ := by
      rw [hM]; bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]; bicategory

end UnitorOmega

namespace ModuleTwoFunctor

open ModuleTwoFunctorData ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (F : ModuleTwoFunctor A B)

/-- The two ways of forming `χ` of a composite with the identity on the left. -/
def leftUnitχIso (c : C) (m : M) : compχApp (ModuleTwoFunctor.id A) F c m ≅ F.χApp c m :=
  whiskerLeftIso (F.χApp c m) (F.mapId (A.actObj c m)) ≪≫ ρ_ (F.χApp c m)

/-- The two ways of forming `χ` of a composite with the identity on the right. -/
def rightUnitχIso (c : C) (m : M) : compχApp F (ModuleTwoFunctor.id B) c m ≅ F.χApp c m :=
  λ_ (F.χApp c m)

/-- The image of the cell `ω` of the identity. -/
theorem map_idω (a b : C) (m : M) :
    (F.mapComp (𝟙 (A.actObj (MC.tensorObj a b) m)) (A.assocApp a b m)).inv ≫
        F.map₂ (idω A a b m).hom ≫
        (F.toPseudofunctor.mapComp₃ (A.assocApp a b m) (A.actHom (𝟙 a) (𝟙 (A.actObj b m)))
          (𝟙 (A.actObj a (A.actObj b m)))).hom =
      (F.mapId _).hom ▷ F.map (A.assocApp a b m) ⊗≫
        F.map (A.assocApp a b m) ◁
          ((F.mapId (A.actObj a (A.actObj b m))).inv ≫
            F.map₂ (A.actIdIso a (A.actObj b m)).inv) ⊗≫
        (F.map (A.assocApp a b m) ≫ F.map (A.actHom (𝟙 a) (𝟙 (A.actObj b m)))) ◁
          (F.mapId (A.actObj a (A.actObj b m))).inv ⊗≫ 𝟙 _ := by
  have hr : ∀ {x y : M} (f : x ⟶ y), F.map₂ (ρ_ f).inv ≫ (F.mapComp f (𝟙 y)).hom =
      (ρ_ (F.map f)).inv ≫ F.map f ◁ (F.mapId y).inv := fun f => by
    rw [← cancel_epi (F.map₂ (ρ_ f).hom), ← F.map₂_comp_assoc, Iso.hom_inv_id, F.map₂_id,
      Category.id_comp, F.toPseudofunctor.map₂_right_unitor]
    simp [← whiskerLeft_comp]
  change (F.mapComp (𝟙 (A.actObj (MC.tensorObj a b) m)) (A.assocApp a b m)).inv ≫
      F.map₂ ((λ_ (A.assocApp a b m)).hom ≫ (ρ_ (A.assocApp a b m)).inv ≫
        A.assocApp a b m ◁ ((A.actIdIso a (A.actObj b m)).inv ≫
          (ρ_ (A.actHom (𝟙 a) (𝟙 (A.actObj b m)))).inv)) ≫
      (F.mapComp (A.assocApp a b m)
        (A.actHom (𝟙 a) (𝟙 (A.actObj b m)) ≫ 𝟙 (A.actObj a (A.actObj b m)))).hom ≫
        F.map (A.assocApp a b m) ◁ (F.mapComp (A.actHom (𝟙 a) (𝟙 (A.actObj b m)))
          (𝟙 (A.actObj a (A.actObj b m)))).hom = _
  rw [F.map₂_comp, F.map₂_comp, F.toPseudofunctor.map₂_left_unitor,
    F.toPseudofunctor.map₂_whisker_left, F.map₂_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp]
  rw [reassoc_of% (hr (A.assocApp a b m)), hr (A.actHom (𝟙 a) (𝟙 (A.actObj b m)))]
  bicategory

/-- The cell `ω` of a composite with the identity on the left. -/
theorem compω_id_left (a b : C) (m : M) :
    (compω (ModuleTwoFunctor.id A) F a b m).hom ≫
        B.assocApp a b (F.obj m) ◁
          (B.act.map₂ (𝟙 (𝟙 a) ×ₘ (leftUnitχIso F b m).hom) ▷
              compχApp (ModuleTwoFunctor.id A) F a (A.actObj b m) ≫
            B.actHom (𝟙 a) (F.χApp b m) ◁ (leftUnitχIso F a (A.actObj b m)).hom) =
      (leftUnitχIso F (MC.tensorObj a b) m).hom ▷ F.map (A.assocApp a b m) ≫
        (F.ω a b m).hom := by
  let k := F.χApp (MC.tensorObj a b) m
  let L := F.χApp a (A.actObj b m)
  let fb := F.χApp b m
  let Bα := B.assocApp a b (F.obj m)
  let z := F.map (A.assocApp a b m)
  let w := F.map (A.actHom (𝟙 a) (𝟙 (A.actObj b m)))
  let q := F.map (𝟙 (A.actObj b m))
  let xa := F.map (𝟙 (A.actObj a (A.actObj b m)))
  let x₀ := F.map (𝟙 (A.actObj (MC.tensorObj a b) m))
  let J₀ := B.act.map₂ (f := 𝟙 a ×ₘ 𝟙 (F.obj (A.actObj b m))) (g := 𝟙 a ×ₘ q)
    (𝟙 (𝟙 a) ×ₘ (F.mapId (A.actObj b m)).inv)
  have hJ : J₀ ≫ B.act.map₂ (f := 𝟙 a ×ₘ q) (g := 𝟙 a ×ₘ 𝟙 (F.obj (A.actObj b m)))
      (𝟙 (𝟙 a) ×ₘ (F.mapId (A.actObj b m)).hom) = 𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp]
    exact (congrArg B.act.map₂ (Prod.ext (Category.comp_id _) (Iso.inv_hom_id _))).trans
      (B.act.map₂_id _)
  have h0 := χNat_id F a (A.actObj b m)
  have hN : L ◁ ((F.mapId (A.actObj a (A.actObj b m))).inv ≫
        F.map₂ (A.actIdIso a (A.actObj b m)).inv) ≫ (F.χNat (𝟙 a) (𝟙 (A.actObj b m))).inv =
      (ρ_ L).hom ≫ (λ_ L).inv ≫ ((B.actIdIso a (F.obj (A.actObj b m))).inv ≫ J₀) ▷ L := by
    rw [← cancel_mono (F.χNat (𝟙 a) (𝟙 (A.actObj b m))).hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id,
      ← cancel_mono (L ◁ (F.map₂ (A.actIdIso a (A.actObj b m)).hom ≫ (F.mapId _).hom))]
    simp only [Category.assoc]
    erw [h0]
    rw [← whiskerLeft_comp, Category.assoc, ← F.map₂_comp_assoc, Iso.inv_hom_id, F.map₂_id,
      Category.id_comp, Iso.inv_hom_id, whiskerLeft_id, ← comp_whiskerRight_assoc, Category.assoc]
    erw [reassoc_of% hJ]
    simp
  have hM : B.actHom (𝟙 a) fb ◁ ((B.actIdIso a (F.obj (A.actObj b m))).inv ≫ J₀) ≫
      (B.mergeRight a fb q).hom ≫ B.act.map₂ (f := 𝟙 a ×ₘ (fb ≫ q)) (g := 𝟙 a ×ₘ fb)
        (𝟙 (𝟙 a) ×ₘ (fb ◁ (F.mapId (A.actObj b m)).hom ≫ (ρ_ fb).hom)) =
      (ρ_ (B.actHom (𝟙 a) fb)).hom := by
    let T := B.toActionData.actLeft a
    have hT : (B.actIdIso a (F.obj (A.actObj b m))).inv = (T.mapId (F.obj (A.actObj b m))).inv := by
      change _ = (B.act.mapId _).inv ≫ B.act.map₂ (𝟙 _)
      rw [PrelaxFunctor.map₂_id, Category.comp_id]
      rfl
    rw [hT]
    rw [show (B.mergeRight a fb q).hom = (T.mapComp fb q).inv from
      (B.toActionData.actLeft_mapComp_inv a fb q).symm]
    change T.map fb ◁ ((T.mapId _).inv ≫ T.map₂ (F.mapId _).inv) ≫ (T.mapComp fb q).inv ≫
      T.map₂ (fb ◁ (F.mapId _).hom ≫ (ρ_ fb).hom) = (ρ_ (T.map fb)).hom
    rw [T.map₂_comp, T.map₂_whisker_left, T.map₂_right_unitor]
    simp only [whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
    simp
  have hC := UnitorOmega.core_left (k := k) (F.mapId _) (F.mapId _) (F.ω a b m).hom _
    (F.χNat (𝟙 a) (𝟙 (A.actObj b m))).inv (B.mergeRight a fb q).hom _ _ hN hM
  let η : 𝟙 (A.actObj (MC.tensorObj a b) m) ≫ A.assocApp a b m ⟶
      A.assocApp a b m ≫ A.actHom (𝟙 a) (𝟙 (A.actObj b m)) ≫ 𝟙 (A.actObj a (A.actObj b m)) :=
    (idω A a b m).hom
  have hL : @Eq ((k ≫ x₀) ≫ z ⟶ Bα ≫ B.actHom (𝟙 a) (fb ≫ q) ≫ L ≫ xa)
      (compω (ModuleTwoFunctor.id A) F a b m).hom
      (𝟙 _ ⊗≫ k ◁ ((F.mapComp (𝟙 _) (A.assocApp a b m)).inv ≫ F.map₂ η ≫
          (F.toPseudofunctor.mapComp₃ (A.assocApp a b m) (A.actHom (𝟙 a) (𝟙 (A.actObj b m)))
            (𝟙 (A.actObj a (A.actObj b m)))).hom) ⊗≫
        (F.ω a b m).hom ▷ (w ≫ xa) ⊗≫
        (Bα ≫ B.actHom (𝟙 a) fb) ◁ (F.χNat (𝟙 a) (𝟙 (A.actObj b m))).inv ▷ xa ⊗≫
        Bα ◁ (B.mergeRight a fb q).hom ▷ (L ≫ xa) ⊗≫ 𝟙 _) :=
    compω_hom (ModuleTwoFunctor.id A) F a b m
  erw [map_idω] at hL
  refine (congrArg (fun t => t ≫
      Bα ◁ (B.act.map₂ (f := 𝟙 a ×ₘ (fb ≫ q)) (g := 𝟙 a ×ₘ fb)
          (𝟙 (𝟙 a) ×ₘ (fb ◁ (F.mapId (A.actObj b m)).hom ≫ (ρ_ fb).hom)) ▷ (L ≫ xa) ≫
        B.actHom (𝟙 a) fb ◁ (L ◁ (F.mapId _).hom ≫ (ρ_ L).hom))) hL).trans ?_
  change @Eq ((k ≫ x₀) ≫ z ⟶ Bα ≫ B.actHom (𝟙 a) fb ≫ L) _
    ((k ◁ (F.mapId (A.actObj (MC.tensorObj a b) m)).hom ≫ (ρ_ k).hom) ▷ z ≫ (F.ω a b m).hom)
  refine Eq.trans ?_ ((congrArg (fun t => 𝟙 _ ⊗≫ t ⊗≫ 𝟙 _) hC).trans ?_)
  · dsimp only [k, L, fb, Bα, z, w, q, xa, x₀, ActionData.mergeRight, Iso.trans_hom]
    bicategory
  · dsimp only [k, L, fb, Bα, z, w, q, xa, x₀]
    bicategory

/-- The cell `ω` of a composite with the identity on the right. -/
theorem compω_id_right (a b : C) (m : M) :
    (compω F (ModuleTwoFunctor.id B) a b m).hom ≫
        B.assocApp a b (F.obj m) ◁
          (B.act.map₂ (𝟙 (𝟙 a) ×ₘ (rightUnitχIso F b m).hom) ▷
              compχApp F (ModuleTwoFunctor.id B) a (A.actObj b m) ≫
            B.actHom (𝟙 a) (F.χApp b m) ◁ (rightUnitχIso F a (A.actObj b m)).hom) =
      (rightUnitχIso F (MC.tensorObj a b) m).hom ▷ F.map (A.assocApp a b m) ≫
        (F.ω a b m).hom := by
  let o₀ := B.actObj (MC.tensorObj a b) (F.obj m)
  let k := F.χApp (MC.tensorObj a b) m
  let L := F.χApp a (A.actObj b m)
  let fb := F.χApp b m
  let Bα := B.assocApp a b (F.obj m)
  let z := F.map (A.assocApp a b m)
  have hM : (B.mergeRight a (𝟙 (B.actObj b (F.obj m))) fb).hom ≫
      B.act.map₂ (f := 𝟙 a ×ₘ (𝟙 (B.actObj b (F.obj m)) ≫ fb)) (g := 𝟙 a ×ₘ fb)
        (𝟙 (𝟙 a) ×ₘ (λ_ fb).hom) =
      (B.actIdIso a (B.actObj b (F.obj m))).hom ▷ B.actHom (𝟙 a) fb ≫
        (λ_ (B.actHom (𝟙 a) fb)).hom := by
    rw [← id_unit_merge]
    simp only [ActionData.mergeRight, ActionData.actHomIso, Iso.trans_hom,
      PrelaxFunctor.map₂Iso_hom, Category.assoc, ← PrelaxFunctor.map₂_comp]
    refine congrArg (fun t => (B.actComp (𝟙 a) (𝟙 a) (𝟙 _) fb).hom ≫ B.act.map₂ t) ?_
    exact Prod.ext (Category.comp_id _) (Category.id_comp _)
  have hC := UnitorOmega.core_right (k := k) (z := z) (F.ω a b m).hom _ _ _ hM
  let η : 𝟙 o₀ ≫ Bα ⟶ Bα ≫ B.actHom (𝟙 a) (𝟙 (B.actObj b (F.obj m))) ≫
      𝟙 (B.actObj a (B.actObj b (F.obj m))) :=
    (λ_ Bα).hom ≫ (ρ_ Bα).inv ≫ Bα ◁ ((B.actIdIso a (B.actObj b (F.obj m))).inv ≫
      (ρ_ (B.actHom (𝟙 a) (𝟙 (B.actObj b (F.obj m))))).inv)
  have hL : @Eq ((𝟙 o₀ ≫ k) ≫ z ⟶
        Bα ≫ B.actHom (𝟙 a) (𝟙 (B.actObj b (F.obj m)) ≫ fb) ≫
          𝟙 (B.actObj a (F.obj (A.actObj b m))) ≫ L)
      (compω F (ModuleTwoFunctor.id B) a b m).hom
      ((α_ _ _ _).hom ≫ 𝟙 o₀ ◁ (𝟙 (k ≫ z) ≫ (F.ω a b m).hom ≫
          𝟙 (Bα ≫ B.actHom (𝟙 a) fb ≫ L) ≫ Bα ◁ 𝟙 (B.actHom (𝟙 a) fb ≫ L)) ≫
        (α_ _ _ _).inv ≫ η ▷ (B.actHom (𝟙 a) fb ≫ L) ≫ (α_ _ _ _).hom ≫
        Bα ◁ ((α_ _ _ _).hom ≫
          B.actHom (𝟙 a) (𝟙 (B.actObj b (F.obj m))) ◁ ((α_ _ _ _).inv ≫
            ((ρ_ (B.actHom (𝟙 a) fb)) ≪≫ (λ_ _).symm).inv ▷ L ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv ≫
          (B.mergeRight a (𝟙 (B.actObj b (F.obj m))) fb).hom ▷
            (𝟙 (B.actObj a (F.obj (A.actObj b m))) ≫ L))) :=
    rfl
  refine (congrArg (fun t => t ≫
      Bα ◁ (B.act.map₂ (f := 𝟙 a ×ₘ (𝟙 (B.actObj b (F.obj m)) ≫ fb)) (g := 𝟙 a ×ₘ fb)
          (𝟙 (𝟙 a) ×ₘ (λ_ fb).hom) ▷ (𝟙 _ ≫ L) ≫
        B.actHom (𝟙 a) fb ◁ (λ_ L).hom)) hL).trans ?_
  change @Eq ((𝟙 o₀ ≫ k) ≫ z ⟶ Bα ≫ B.actHom (𝟙 a) fb ≫ L) _
    ((λ_ k).hom ▷ z ≫ (F.ω a b m).hom)
  refine Eq.trans ?_ ((congrArg (fun t => 𝟙 _ ⊗≫ t ⊗≫ 𝟙 _) hC).trans ?_)
  · dsimp only [k, L, fb, Bα, z, o₀, η, ActionData.mergeRight, Iso.trans_hom]
    simp only [Iso.trans_inv, Iso.symm_inv, Category.id_comp, Category.comp_id, whiskerLeft_id]
    bicategory
  · dsimp only [k, L, fb, Bα, z, o₀]
    bicategory

/-- The cell `γ` of a composite with the identity on the left. -/
theorem compγ_id_left (m : M) :
    (compγ (ModuleTwoFunctor.id A) F m).hom ≫
        (leftUnitχIso F MC.tensorUnit.unit m).hom ▷ F.map (A.unitApp m) = (F.γ m).hom := by
  let k := F.χApp MC.tensorUnit.unit m
  change ((F.γ m).hom ≫ k ◁ (F.map₂ (λ_ (A.unitApp m)).inv ≫ (F.mapComp (𝟙 _) _).hom) ≫
      (α_ _ _ _).inv) ≫ (k ◁ (F.mapId _).hom ≫ (ρ_ k).hom) ▷ F.map (A.unitApp m) = _
  have hl : F.map₂ (λ_ (A.unitApp m)).inv ≫ (F.mapComp (𝟙 _) (A.unitApp m)).hom =
      (λ_ (F.map (A.unitApp m))).inv ≫ (F.mapId _).inv ▷ F.map (A.unitApp m) := by
    rw [← cancel_epi (F.map₂ (λ_ (A.unitApp m)).hom), ← F.map₂_comp_assoc, Iso.hom_inv_id,
      F.map₂_id, Category.id_comp, F.toPseudofunctor.map₂_left_unitor]
    simp
  rw [hl]
  simp
  exact Category.comp_id _

/-- The cell `γ` of a composite with the identity on the right. -/
theorem compγ_id_right (m : M) :
    (compγ F (ModuleTwoFunctor.id B) m).hom ≫
        (rightUnitχIso F MC.tensorUnit.unit m).hom ▷ F.map (A.unitApp m) = (F.γ m).hom := by
  change ((λ_ (B.unitApp (F.obj m))).inv ≫ 𝟙 _ ◁ ((F.γ m).hom ≫ 𝟙 _) ≫ (α_ _ _ _).inv) ≫
    (λ_ (F.χApp MC.tensorUnit.unit m)).hom ▷ F.map (A.unitApp m) = _
  rw [Category.comp_id]
  bicategory

/-- The squares of `χ` of a composite with the identity on the left. -/
theorem compχNat_id_left {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    SquareComm (compχNat (ModuleTwoFunctor.id A) F f x) (F.χNat f x) (leftUnitχIso F c m).hom
      (leftUnitχIso F c' m').hom := by
  let u : A.actObj c m ⟶ A.actObj c' m' := A.actHom f x
  have h : SquareComm (F.toPseudofunctor.mapSquare (idNat u)) (idNat (F.map u))
      (F.mapId (A.actObj c m)).hom (F.mapId (A.actObj c' m')).hom :=
    SquareComm.mapId_hom F.toPseudofunctor u
  exact (h.whiskerLeft (F.χNat f x)).comp (SquareComm.rightUnitor_hom (F.χNat f x))

/-- The squares of `χ` of a composite with the identity on the right. -/
theorem compχNat_id_right {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    SquareComm (compχNat F (ModuleTwoFunctor.id B) f x) (F.χNat f x) (rightUnitχIso F c m).hom
      (rightUnitχIso F c' m').hom := by
  change SquareComm (pasteNat (idNat (B.actHom f (F.map x)))
    ((Pseudofunctor.id N).mapSquare (F.χNat f x))) _ _ _
  rw [id_mapSquare]
  exact SquareComm.leftUnitor_hom (F.χNat f x)

end ModuleTwoFunctor

end HigherFusion
