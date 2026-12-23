import Canon.HigherFusion.FusionTwo.ModuleCells
import Canon.HigherFusion.FusionTwo.ModuleBicategory
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ActionSquares

/-!
# Whiskering of module modifications by module 2-functors

The image of a module modification under a module 2-functor, and its restriction along one,
commute with the comparisons of the whiskered transformations.

## Main results

* `HigherFusion.ModuleTwoFunctor.postWhisker_mem`: images of module modifications.
* `HigherFusion.ModuleTwoFunctor.preWhisker_mem`: restrictions of module modifications.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

open ModuleTwoFunctorData ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}

/-- The square of `χ` is natural in its 2-morphism. -/
theorem χNat_natural (F : ModuleTwoFunctor A B) {c c' : C} {m m' : M} {f f' : c ⟶ c'}
    {x x' : m ⟶ m'} (η : f ⟶ f') (θ : x ⟶ x') :
    B.act.map₂ (η ×ₘ F.map₂ θ) ▷ F.χApp c' m' ≫ (F.χNat f' x').hom =
      (F.χNat f x).hom ≫ F.χApp c m ◁ F.map₂ (A.act.map₂ (η ×ₘ θ)) :=
  F.χ.naturality_naturality (show (f ×ₘ x : (c, m) ⟶ (c', m')) ⟶ f' ×ₘ x' from η ×ₘ θ)

/-- The image of a module modification under a module 2-functor commutes with the comparisons. -/
theorem postWhisker_mem {F F' : ModuleTwoFunctor A B} {θ θ' : Transformation F F'}
    {Γ : θ.trans ⟶ θ'.trans} (hΓ : Transformation.IsModuleModification Γ)
    (G : ModuleTwoFunctor B D) (c : C) (m : M) :
    compχApp F G c m ◁ G.map₂ (Γ.as.app (A.actObj c m)) ≫ (postComparison θ' G c m).hom =
      (postComparison θ G c m).hom ≫
        D.act.map₂ (𝟙 (𝟙 c) ×ₘ G.map₂ (Γ.as.app m)) ▷ compχApp F' G c m := by
  have h := congrArg G.map₂ (hΓ c m)
  have hχ := χNat_natural G (𝟙 (𝟙 c)) (Γ.as.app m)
  have hχ' : G.χApp c (F.obj m) ◁ G.map₂ (B.act.map₂ (𝟙 (𝟙 c) ×ₘ Γ.as.app m)) ≫
        (G.χNat (𝟙 c) (θ'.trans.app m)).inv =
      (G.χNat (𝟙 c) (θ.trans.app m)).inv ≫
        D.act.map₂ (𝟙 (𝟙 c) ×ₘ G.map₂ (Γ.as.app m)) ▷ G.χApp c (F'.obj m) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hχ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [PrelaxFunctor.map₂_comp, G.toPseudofunctor.map₂_whisker_left,
    G.toPseudofunctor.map₂_whisker_right, Category.assoc] at h
  rw [← cancel_mono (G.mapComp _ _).hom] at h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  simp only [compχApp, postComparison, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom]
  calc
    _ = 𝟙 _ ⊗≫ G.χApp c (F.obj m) ◁ ((G.map (F.χApp c m) ◁ G.map₂ (Γ.as.app (A.actObj c m)) ≫
          (G.mapComp _ _).inv) ≫ G.map₂ (θ'.comparison c m).hom ≫ (G.mapComp _ _).hom) ⊗≫
          (G.χNat (𝟙 c) (θ'.trans.app m)).inv ▷ G.map (F'.χApp c m) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ G.χApp c (F.obj m) ◁ ((G.mapComp _ _).inv ≫ G.map₂ (θ.comparison c m).hom ≫
          (G.mapComp _ _).hom) ⊗≫
          (G.χApp c (F.obj m) ◁ G.map₂ (B.act.map₂ (𝟙 (𝟙 c) ×ₘ Γ.as.app m)) ≫
            (G.χNat (𝟙 c) (θ'.trans.app m)).inv) ▷ G.map (F'.χApp c m) ⊗≫ 𝟙 _ := by
      rw [← cancel_epi (G.mapComp _ _).inv] at h
      simp only [Iso.inv_hom_id_assoc] at h
      simp only [Category.assoc, h]
      bicategory
    _ = _ := by
      rw [hχ']
      bicategory

/-- The restriction of a module modification along a module 2-functor commutes with the
comparisons. -/
theorem preWhisker_mem (F : ModuleTwoFunctor A B) {G G' : ModuleTwoFunctor B D}
    {θ θ' : Transformation G G'} {Γ : θ.trans ⟶ θ'.trans}
    (hΓ : Transformation.IsModuleModification Γ) (c : C) (m : M) :
    compχApp F G c m ◁ Γ.as.app (F.obj (A.actObj c m)) ≫ (preComparison F θ' c m).hom =
      (preComparison F θ c m).hom ≫
        D.act.map₂ (𝟙 (𝟙 c) ×ₘ Γ.as.app (F.obj m)) ▷ compχApp F G' c m := by
  have h := hΓ c (F.obj m)
  have hn := Γ.as.naturality (F.χApp c m)
  simp only [compχApp, preComparison, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ G.χApp c (F.obj m) ◁ (G.map (F.χApp c m) ◁ Γ.as.app (F.obj (A.actObj c m)) ≫
          (θ'.trans.naturality (F.χApp c m)).hom) ⊗≫
          (θ'.comparison c (F.obj m)).hom ▷ G'.map (F.χApp c m) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ G.χApp c (F.obj m) ◁ (θ.trans.naturality (F.χApp c m)).hom ⊗≫
          (G.χApp c (F.obj m) ◁ Γ.as.app (B.actObj c (F.obj m)) ≫
            (θ'.comparison c (F.obj m)).hom) ▷ G'.map (F.χApp c m) ⊗≫ 𝟙 _ := by
      rw [hn]; bicategory
    _ = _ := by
      rw [h]; bicategory

/-- The square of `χ` at two identities. -/
theorem χNat_id (F : ModuleTwoFunctor A B) (c : C) (m : M) :
    (F.χNat (𝟙 c) (𝟙 m)).hom ≫
        F.χApp c m ◁ (F.map₂ (A.actIdIso c m).hom ≫ (F.mapId (A.actObj c m)).hom) =
      (B.act.map₂ (𝟙 (𝟙 c) ×ₘ (F.mapId m).hom) ≫ (B.actIdIso c (F.obj m)).hom) ▷ F.χApp c m ≫
        (λ_ (F.χApp c m)).hom ≫ (ρ_ (F.χApp c m)).inv :=
  F.χ.naturality_id (c, m)

/-- The restriction of the identity transformation has the comparison of an identity. -/
theorem preWhiskerId_mem (F : ModuleTwoFunctor A B) (G : ModuleTwoFunctor B D) (c : C) (m : M) :
    (preComparison F (𝟙 G : G ⟶ G) c m).hom =
      (ρ_ (compχApp F G c m)).hom ≫ (λ_ (compχApp F G c m)).inv ≫
        (D.actIdIso c (G.obj (F.obj m))).inv ▷ compχApp F G c m := by
  change (α_ (G.χApp c (F.obj m)) (G.map (F.χApp c m)) (𝟙 _)).hom ≫
      G.χApp c (F.obj m) ◁ ((ρ_ (G.map (F.χApp c m))).hom ≫ (λ_ _).inv) ≫
      (α_ _ _ _).inv ≫
      ((ρ_ (G.χApp c (F.obj m))).hom ≫ (λ_ _).inv ≫
        (D.actIdIso c (G.obj (F.obj m))).inv ▷ G.χApp c (F.obj m)) ▷ G.map (F.χApp c m) ≫
      (α_ _ _ _).hom = _
  dsimp only [compχApp]
  bicategory

/-- The image of the identity transformation has the comparison of an identity, up to the unit
constraint. -/
theorem postWhiskerId_mem (F : ModuleTwoFunctor A B) (G : ModuleTwoFunctor B D) (c : C) (m : M) :
    compχApp F G c m ◁ (G.mapId (F.obj (A.actObj c m))).hom ≫
        (ρ_ (compχApp F G c m)).hom ≫ (λ_ (compχApp F G c m)).inv ≫
          (D.actIdIso c (G.obj (F.obj m))).inv ▷ compχApp F G c m =
      (postComparison (𝟙 F : F ⟶ F) G c m).hom ≫
        D.act.map₂ (𝟙 (𝟙 c) ×ₘ (G.mapId (F.obj m)).hom) ▷ compχApp F G c m := by
  have hl : G.map₂ (λ_ (F.χApp c m)).inv ≫ (G.mapComp (𝟙 _) (F.χApp c m)).hom =
      (λ_ (G.map (F.χApp c m))).inv ≫ (G.mapId _).inv ▷ G.map (F.χApp c m) := by
    rw [← cancel_epi (G.map₂ (λ_ (F.χApp c m)).hom), ← G.map₂_comp_assoc, Iso.hom_inv_id,
      G.map₂_id, Category.id_comp, G.toPseudofunctor.map₂_left_unitor]
    simp
  have hr : (G.mapComp (F.χApp c m) (𝟙 _)).inv ≫ G.map₂ (ρ_ (F.χApp c m)).hom =
      G.map (F.χApp c m) ◁ (G.mapId _).hom ≫ (ρ_ (G.map (F.χApp c m))).hom := by
    rw [G.toPseudofunctor.map₂_right_unitor, Iso.inv_hom_id_assoc]
  have hw : G.map₂ ((B.actIdIso c (F.obj m)).inv ▷ F.χApp c m) ≫ (G.mapComp _ _).hom =
      (G.mapComp (𝟙 _) (F.χApp c m)).hom ≫
        G.map₂ (B.actIdIso c (F.obj m)).inv ▷ G.map (F.χApp c m) := by
    rw [G.toPseudofunctor.map₂_whisker_right]
    simp
  have h0 := χNat_id G c (F.obj m)
  rw [← Iso.eq_inv_comp] at h0
  have hχ : G.χApp c (F.obj m) ◁ ((G.mapId (B.actObj c (F.obj m))).inv ≫
        G.map₂ (B.actIdIso c (F.obj m)).inv) ≫ (G.χNat (𝟙 c) (𝟙 (F.obj m))).inv ≫
        D.act.map₂ (𝟙 (𝟙 c) ×ₘ (G.mapId (F.obj m)).hom) ▷ G.χApp c (F.obj m) =
      (ρ_ (G.χApp c (F.obj m))).hom ≫ (λ_ _).inv ≫
        (D.actIdIso c (G.obj (F.obj m))).inv ▷ G.χApp c (F.obj m) := by
    rw [← cancel_mono ((D.actIdIso c (G.obj (F.obj m))).hom ▷ G.χApp c (F.obj m) ≫
      (λ_ (G.χApp c (F.obj m))).hom ≫ (ρ_ (G.χApp c (F.obj m))).inv)]
    simp only [comp_whiskerRight, Category.assoc] at h0 ⊢
    rw [← h0, ← whiskerLeft_comp, Category.assoc, ← G.map₂_comp_assoc, Iso.inv_hom_id, G.map₂_id,
      Category.id_comp, Iso.inv_hom_id, whiskerLeft_id, inv_hom_whiskerRight_assoc,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  have hK : (G.mapComp (F.χApp c m) (𝟙 _)).inv ≫ G.map₂ (idComparison F c m).hom ≫
        (G.mapComp _ _).hom =
      G.map (F.χApp c m) ◁ (G.mapId _).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (G.mapId _).inv ▷ G.map (F.χApp c m) ≫
          G.map₂ (B.actIdIso c (F.obj m)).inv ▷ G.map (F.χApp c m) := by
    simp only [idComparison, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      PrelaxFunctor.map₂_comp, Category.assoc]
    rw [reassoc_of% hr, hw, reassoc_of% hl]
  change _ = ((α_ (G.χApp c (F.obj m)) (G.map (F.χApp c m)) (G.map (𝟙 _))).hom ≫
      G.χApp c (F.obj m) ◁ ((G.mapComp _ _).inv ≫ G.map₂ (idComparison F c m).hom ≫
        (G.mapComp _ _).hom) ≫ (α_ _ _ _).inv ≫
      (G.χNat (𝟙 c) (𝟙 (F.obj m))).inv ▷ G.map (F.χApp c m) ≫ (α_ _ _ _).hom) ≫ _
  rw [hK]
  dsimp only [compχApp]
  calc
    _ = 𝟙 _ ⊗≫ G.χApp c (F.obj m) ◁ G.map (F.χApp c m) ◁ (G.mapId _).hom ⊗≫
          ((ρ_ (G.χApp c (F.obj m))).hom ≫ (λ_ _).inv ≫
            (D.actIdIso c (G.obj (F.obj m))).inv ▷ G.χApp c (F.obj m)) ▷ G.map (F.χApp c m) ⊗≫
          𝟙 _ := by bicategory
    _ = _ := by
      rw [← hχ]
      bicategory

/-- The restriction of a composite has the pasted comparisons of the restrictions. -/
theorem preWhiskerComp_mem (F : ModuleTwoFunctor A B) {G G' G'' : ModuleTwoFunctor B D}
    (θ : G ⟶ G') (φ : G' ⟶ G'') (c : C) (m : M) :
    (preComparison F (θ ≫ φ) c m).hom =
      (pasteNat (preComparison F θ c m) (preComparison F φ c m)).hom ≫
        (D.mergeRight c (θ.trans.app (F.obj m)) (φ.trans.app (F.obj m))).hom ▷
          compχApp F G'' c m := by
  have e : ((θ ≫ φ).trans.naturality (F.χApp c m)).hom =
      (pasteNat (θ.trans.naturality (F.χApp c m)) (φ.trans.naturality (F.χApp c m))).hom :=
    congrArg Iso.hom (naturality_comp_eq_pasteNat θ.trans φ.trans (F.χApp c m))
  have e' : ((θ ≫ φ).comparison c (F.obj m)).hom =
      (pasteNat (θ.comparison c (F.obj m)) (φ.comparison c (F.obj m))).hom ≫
        (D.mergeRight c (θ.trans.app (F.obj m)) (φ.trans.app (F.obj m))).hom ▷
          G''.χApp c (F.obj m) :=
    θ.compComparison_hom φ c (F.obj m)
  change (α_ (G.χApp c (F.obj m)) (G.map (F.χApp c m))
        ((θ ≫ φ).trans.app (F.obj (A.actObj c m)))).hom ≫
      G.χApp c (F.obj m) ◁ ((θ ≫ φ).trans.naturality (F.χApp c m)).hom ≫ (α_ _ _ _).inv ≫
      ((θ ≫ φ).comparison c (F.obj m)).hom ▷ G''.map (F.χApp c m) ≫ (α_ _ _ _).hom = _
  rw [e, e']
  dsimp only [compχApp, preComparison, comp_trans, Pseudofunctor.StrongTrans.comp_app]
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ G.χApp c (F.obj m) ◁ (θ.trans.naturality (F.χApp c m)).hom ▷
            φ.trans.app (F.obj (A.actObj c m)) ⊗≫
          ((G.χApp c (F.obj m) ≫ θ.trans.app (B.actObj c (F.obj m))) ◁
              (φ.trans.naturality (F.χApp c m)).hom ≫
            (θ.comparison c (F.obj m)).hom ▷
              (φ.trans.app (B.actObj c (F.obj m)) ≫ G''.map (F.χApp c m))) ⊗≫
          D.actHom (𝟙 c) (θ.trans.app (F.obj m)) ◁
            (φ.comparison c (F.obj m)).hom ▷ G''.map (F.χApp c m) ⊗≫
          (D.mergeRight c (θ.trans.app (F.obj m)) (φ.trans.app (F.obj m))).hom ▷
            (G''.χApp c (F.obj m) ≫ G''.map (F.χApp c m)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- The squares of `χ` at two 1-morphisms paste to the square at their composite. -/
theorem χNat_comp (F : ModuleTwoFunctor A B) (c : C) {m m' m'' : M} (x : m ⟶ m') (y : m' ⟶ m'') :
    ((B.mergeRight c (F.map x) (F.map y)).hom ≫
          B.act.map₂ (𝟙 (𝟙 c) ×ₘ (F.mapComp x y).inv)) ▷ F.χApp c m'' ≫
        (F.χNat (𝟙 c) (x ≫ y)).hom =
      (sqVPaste (F.χNat (𝟙 c) x) (F.χNat (𝟙 c) y)).hom ≫
        F.χApp c m ◁ ((F.mapComp (A.actHom (𝟙 c) x) (A.actHom (𝟙 c) y)).inv ≫
          F.map₂ (A.mergeRight c x y).hom) := by
  let L := ((Pseudofunctor.id C).prod F.toPseudofunctor).comp B.act
  let R := A.act.comp F.toPseudofunctor
  let X : ((c, m) : C × M) ⟶ (c, m') := 𝟙 c ×ₘ x
  let Y : ((c, m') : C × M) ⟶ (c, m'') := 𝟙 c ×ₘ y
  let η : X ≫ Y ⟶ (𝟙 c ×ₘ (x ≫ y)) := (λ_ (𝟙 c)).hom ×ₘ 𝟙 (x ≫ y)
  have h₁ : LegsComm (sqVPaste (F.χNat (𝟙 c) x) (F.χNat (𝟙 c) y)) (F.χ.naturality (X ≫ Y))
      (L.mapComp X Y).inv (R.mapComp X Y).inv := F.χ.naturality_sqVPaste X Y
  have h₂ : LegsComm (F.χ.naturality (X ≫ Y)) (F.χNat (𝟙 c) (x ≫ y)) (L.map₂ η) (R.map₂ η) :=
    F.χ.naturality_naturality η
  have h := h₁.comp h₂
  unfold LegsComm at h
  have el : (L.mapComp X Y).inv ≫ L.map₂ η =
      (B.mergeRight c (F.map x) (F.map y)).hom ≫
        B.act.map₂ (𝟙 (𝟙 c) ×ₘ (F.mapComp x y).inv) := by
    let p : ((c, F.obj m) : C × N) ⟶ (c, F.obj m') := 𝟙 c ×ₘ F.map x
    let q : ((c, F.obj m') : C × N) ⟶ (c, F.obj m'') := 𝟙 c ×ₘ F.map y
    let i : p ≫ q ⟶ ((𝟙 c ≫ 𝟙 c) ×ₘ F.map (x ≫ y)) := 𝟙 _ ×ₘ (F.mapComp x y).inv
    let j : (((𝟙 c ≫ 𝟙 c) ×ₘ F.map (x ≫ y)) : ((c, F.obj m) : C × N) ⟶ _) ⟶
        (𝟙 c ×ₘ F.map (x ≫ y)) := (λ_ (𝟙 c)).hom ×ₘ F.map₂ (𝟙 (x ≫ y))
    let k : p ≫ q ⟶ (𝟙 c ×ₘ (F.map x ≫ F.map y)) := (λ_ (𝟙 c)).hom ×ₘ 𝟙 _
    let l : ((𝟙 c ×ₘ (F.map x ≫ F.map y)) : ((c, F.obj m) : C × N) ⟶ (c, F.obj m'')) ⟶
        (𝟙 c ×ₘ F.map (x ≫ y)) := 𝟙 (𝟙 c) ×ₘ (F.mapComp x y).inv
    have e : i ≫ j = k ≫ l := by
      refine Prod.ext ?_ ?_
      · change 𝟙 _ ≫ (λ_ (𝟙 c)).hom = (λ_ (𝟙 c)).hom ≫ 𝟙 _
        simp
      · change (F.mapComp x y).inv ≫ F.map₂ (𝟙 (x ≫ y)) = 𝟙 _ ≫ (F.mapComp x y).inv
        simp
    change ((B.act.mapComp p q).inv ≫ B.act.map₂ i) ≫ B.act.map₂ j =
      ((B.act.mapComp p q).inv ≫ B.act.map₂ k) ≫ B.act.map₂ l
    simp only [Category.assoc, ← PrelaxFunctor.map₂_comp, e]
  have er : (R.mapComp X Y).inv ≫ R.map₂ η =
      (F.mapComp (A.actHom (𝟙 c) x) (A.actHom (𝟙 c) y)).inv ≫
        F.map₂ (A.mergeRight c x y).hom := by
    change ((F.mapComp (A.act.map X) (A.act.map Y)).inv ≫ F.map₂ (A.act.mapComp X Y).inv) ≫
      F.map₂ (A.act.map₂ η) = (F.mapComp _ _).inv ≫
        F.map₂ ((A.act.mapComp X Y).inv ≫ A.act.map₂ η)
    simp
  exact (congrArg (fun t => t ▷ F.χApp c m'' ≫ (F.χNat (𝟙 c) (x ≫ y)).hom) el.symm).trans
    (h.trans (congrArg (fun t => (sqVPaste (F.χNat (𝟙 c) x) (F.χNat (𝟙 c) y)).hom ≫
      F.χApp c m ◁ t) er))

/-- The image of a composite has the pasted comparisons of the images, up to the composition
constraint. -/
theorem postWhiskerComp_mem {F F' F'' : ModuleTwoFunctor A B} (θ : F ⟶ F') (φ : F' ⟶ F'')
    (G : ModuleTwoFunctor B D) (c : C) (m : M) :
    compχApp F G c m ◁ (G.mapComp (θ.trans.app (A.actObj c m)) (φ.trans.app (A.actObj c m))).hom ≫
        (pasteNat (postComparison θ G c m) (postComparison φ G c m)).hom ≫
        (D.mergeRight c (G.map (θ.trans.app m)) (G.map (φ.trans.app m))).hom ▷
          compχApp F'' G c m =
      (postComparison (θ ≫ φ) G c m).hom ≫
        D.act.map₂ (𝟙 (𝟙 c) ×ₘ (G.mapComp (θ.trans.app m) (φ.trans.app m)).hom) ▷
          compχApp F'' G c m := by
  let T := G.toPseudofunctor
  let a := θ.trans.app (A.actObj c m)
  let b := φ.trans.app (A.actObj c m)
  let u := B.actHom (𝟙 c) (θ.trans.app m)
  let v := B.actHom (𝟙 c) (φ.trans.app m)
  let mB := (B.mergeRight c (θ.trans.app m) (φ.trans.app m)).hom
  let mD := (D.mergeRight c (G.map (θ.trans.app m)) (G.map (φ.trans.app m))).hom
  let g : D.actHom (𝟙 c) (G.map (θ.trans.app m ≫ φ.trans.app m)) ⟶
      D.actHom (𝟙 c) (G.map (θ.trans.app m) ≫ G.map (φ.trans.app m)) := D.act.map₂
          (𝟙 (𝟙 c) ×ₘ (G.mapComp (θ.trans.app m) (φ.trans.app m)).hom)
  have hS : T.map (F.χApp c m) ◁ (T.mapComp a b).hom ≫
        (pasteNat (T.mapSquare (θ.comparison c m)) (T.mapSquare (φ.comparison c m))).hom ≫
          ((T.mapComp u v).inv ≫ T.map₂ mB) ▷ T.map (F''.χApp c m) =
      (T.mapComp (F.χApp c m) (a ≫ b)).inv ≫ T.map₂ ((θ ≫ φ).comparison c m).hom ≫
        (T.mapComp _ (F''.χApp c m)).hom := by
    have h := SquareComm.mapComp_hom T (θ.comparison c m) (φ.comparison c m)
    unfold SquareComm at h
    rw [reassoc_of% h, ← comp_whiskerRight, Iso.hom_inv_id_assoc]
    have e : ((θ ≫ φ).comparison c m).hom = (pasteNat (θ.comparison c m) (φ.comparison c m)).hom ≫
        mB ▷ F''.χApp c m := θ.compComparison_hom φ c m
    rw [e]
    dsimp only [comp_trans, Pseudofunctor.StrongTrans.comp_app, a, b]
    simp [Pseudofunctor.mapSquare, T, mB, G.toPseudofunctor.map₂_whisker_right]
  have hN := χNat_comp G c (θ.trans.app m) (φ.trans.app m)
  have hχ : G.χApp c (F.obj m) ◁ ((T.mapComp u v).inv ≫ T.map₂ mB) ≫
        (G.χNat (𝟙 c) (θ.trans.app m ≫ φ.trans.app m)).inv ≫ g ▷ G.χApp c (F''.obj m) =
      (sqVPaste (G.χNat (𝟙 c) (θ.trans.app m)) (G.χNat (𝟙 c) (φ.trans.app m))).inv ≫
        mD ▷ G.χApp c (F''.obj m) := by
    rw [← cancel_epi (sqVPaste (G.χNat (𝟙 c) (θ.trans.app m))
      (G.χNat (𝟙 c) (φ.trans.app m))).hom, Iso.hom_inv_id_assoc]
    erw [← reassoc_of% hN]
    rw [Iso.hom_inv_id_assoc, ← comp_whiskerRight, Category.assoc]
    refine congrArg (· ▷ _) ?_
    have hg' : D.act.map₂ (𝟙 (𝟙 c) ×ₘ (G.mapComp (θ.trans.app m) (φ.trans.app m)).inv) ≫ g =
        𝟙 _ := by
      rw [← PrelaxFunctor.map₂_comp]
      refine Eq.trans (congrArg D.act.map₂ (Prod.ext ?_ ?_)) (D.act.map₂_id _)
      · exact Category.comp_id _
      · exact Iso.inv_hom_id _
    erw [hg', Category.comp_id]
  change _ = ((α_ (G.χApp c (F.obj m)) (T.map (F.χApp c m)) (T.map (a ≫ b))).hom ≫
      G.χApp c (F.obj m) ◁ ((T.mapComp (F.χApp c m) (a ≫ b)).inv ≫
        T.map₂ ((θ ≫ φ).comparison c m).hom ≫ (T.mapComp _ (F''.χApp c m)).hom) ≫
      (α_ _ _ _).inv ≫
      (G.χNat (𝟙 c) (θ.trans.app m ≫ φ.trans.app m)).inv ▷ T.map (F''.χApp c m) ≫
      (α_ _ _ _).hom) ≫ g ▷ compχApp F'' G c m
  rw [← hS]
  change (G.χApp c (F.obj m) ≫ T.map (F.χApp c m)) ◁ (T.mapComp a b).hom ≫
      (pasteNat
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (T.mapSquare (θ.comparison c m)) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (G.χNat (𝟙 c) (θ.trans.app m)).symm _ ≪≫ α_ _ _ _)
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (T.mapSquare (φ.comparison c m)) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (G.χNat (𝟙 c) (φ.trans.app m)).symm _ ≪≫ α_ _ _ _)).hom ≫
      mD ▷ (G.χApp c (F''.obj m) ≫ T.map (F''.χApp c m)) = _
  simp only [compχApp, pasteNat, sqVPaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Category.assoc] at hχ ⊢
  calc
    _ = 𝟙 _ ⊗≫ G.χApp c (F.obj m) ◁ T.map (F.χApp c m) ◁ (T.mapComp a b).hom ⊗≫
          G.χApp c (F.obj m) ◁ (T.mapSquare (θ.comparison c m)).hom ▷ T.map b ⊗≫
          ((G.χNat (𝟙 c) (θ.trans.app m)).inv ▷ (T.map (F'.χApp c m) ≫ T.map b) ≫
            (D.actHom (𝟙 c) (G.map (θ.trans.app m)) ≫ G.χApp c (F'.obj m)) ◁
              (T.mapSquare (φ.comparison c m)).hom) ⊗≫
          D.actHom (𝟙 c) (G.map (θ.trans.app m)) ◁
            (G.χNat (𝟙 c) (φ.trans.app m)).inv ▷ T.map (F''.χApp c m) ⊗≫
          mD ▷ (G.χApp c (F''.obj m) ≫ T.map (F''.χApp c m)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ G.χApp c (F.obj m) ◁ (T.map (F.χApp c m) ◁ (T.mapComp a b).hom ⊗≫
            (T.mapSquare (θ.comparison c m)).hom ▷ T.map b ⊗≫
            T.map u ◁ (T.mapSquare (φ.comparison c m)).hom ⊗≫
              𝟙 ((T.map u ≫ T.map v) ≫ T.map (F''.χApp c m))) ⊗≫
          ((α_ _ _ _).inv ≫ (G.χNat (𝟙 c) (θ.trans.app m)).inv ▷ T.map v ≫ (α_ _ _ _).hom ≫
            D.actHom (𝟙 c) (G.map (θ.trans.app m)) ◁ (G.χNat (𝟙 c) (φ.trans.app m)).inv ≫
            (α_ _ _ _).inv ≫ mD ▷ G.χApp c (F''.obj m)) ▷ T.map (F''.χApp c m) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      rw [← hχ]
      bicategory

end HigherFusion.ModuleTwoFunctor
