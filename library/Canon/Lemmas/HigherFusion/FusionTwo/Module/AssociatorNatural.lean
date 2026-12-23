import Canon.HigherFusion.FusionTwo.ModuleWhiskering
import Canon.Lemmas.HigherFusion.FusionTwo.Module.TransformationCoherence
import Canon.Lemmas.HigherFusion.FusionTwo.Module.WhiskerModifications
import Canon.Lemmas.Bicategory.SquareCalculus

/-!
# Whiskered transformations and the two bracketings of a composite

The comparisons of whiskered module transformations agree with those of the whiskerings in the
other bracketing, read through the isomorphisms between the 1-morphisms `χ` of the bracketings.

## Main results

* `HigherFusion.ChangeComparison.core_natural`: the identity squares between two changed
  comparisons satisfy the equation of a module modification.
* `HigherFusion.ModuleTwoFunctor.preComparison_bracketing`,
  `HigherFusion.ModuleTwoFunctor.prePostComparison_bracketing`,
  `HigherFusion.ModuleTwoFunctor.postComparison_bracketing`: the three correspondences.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄ w₅ v₅ u₅

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

namespace ChangeComparison

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {o₀ o₁ p₀ p₁ : Q}

/-- The equation of a module modification for the identity square between a transformation and
the transformation read through changed comparisons. -/
theorem core_natural {χ χ' : o₀ ⟶ o₁} {χ₁ χ₁' : p₀ ⟶ p₁} {T₁ : o₁ ⟶ p₁} {T₀ : o₀ ⟶ p₀}
    {J : o₀ ⟶ o₀} {J' : p₀ ⟶ p₀} {RA RB : o₀ ⟶ p₀} (κ : χ ≫ T₁ ≅ T₀ ≫ χ₁)
    (κ' : χ' ≫ T₁ ≅ T₀ ≫ χ₁') (e : χ ≅ χ') (e₁ : χ₁ ≅ χ₁') (ι : J ≅ 𝟙 o₀) (ι' : J' ≅ 𝟙 p₀)
    (mA : J ≫ T₀ ⟶ RA) (mB : T₀ ≫ J' ⟶ RB) (uA : RA ≅ T₀) (uB : RB ⟶ T₀) (w : RB ⟶ RA)
    (hA : ι.inv ▷ T₀ ≫ mA ≫ uA.hom = (λ_ T₀).hom)
    (hB : T₀ ◁ ι'.inv ≫ mB ≫ uB = (ρ_ T₀).hom) (hw : w ≫ uA.hom = uB)
    (h : κ.hom ≫ T₀ ◁ e₁.hom = e.hom ▷ T₁ ≫ κ'.hom) :
    χ ◁ ((ρ_ T₁).hom ≫ (λ_ T₁).inv) ≫
        (pasteNat (whiskerRightIso e (𝟙 o₁) ≪≫
            (ρ_ χ' ≪≫ (λ_ χ').symm ≪≫ whiskerRightIso ι.symm χ')) κ').hom ≫ mA ▷ χ₁' =
      ((pasteNat κ (whiskerRightIso e₁ (𝟙 p₁) ≪≫
            (ρ_ χ₁' ≪≫ (λ_ χ₁').symm ≪≫ whiskerRightIso ι'.symm χ₁'))).hom ≫ mB ▷ χ₁') ≫
        w ▷ χ₁' := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  have hA' : ι.inv ▷ T₀ ≫ mA = (λ_ T₀).hom ≫ uA.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, hA]
  have hB' : T₀ ◁ ι'.inv ≫ mB ≫ w = (ρ_ T₀).hom ≫ uA.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, Category.assoc, hw, hB]
  calc
    _ = 𝟙 _ ⊗≫ e.hom ▷ T₁ ⊗≫ (ι.inv ▷ (χ' ≫ T₁) ≫ J ◁ κ'.hom) ⊗≫ mA ▷ χ₁' := by bicategory
    _ = 𝟙 _ ⊗≫ (e.hom ▷ T₁ ≫ κ'.hom) ⊗≫ (ι.inv ▷ T₀ ≫ mA) ▷ χ₁' := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (κ.hom ≫ T₀ ◁ e₁.hom) ⊗≫ (T₀ ◁ ι'.inv ≫ mB ≫ w) ▷ χ₁' := by
      rw [hA', hB', ← h]; bicategory
    _ = _ := by bicategory

/-- An identity square commutes with a square on it, pasted on either side with an identity. -/
theorem idNat_natural {a a' b b' : Q} {u : a ⟶ a'} {q : a' ⟶ b'} {p : a ⟶ b} {w : b ⟶ b'}
    (n : u ≫ q ≅ p ≫ w) :
    u ◁ (ρ_ q ≪≫ (λ_ q).symm).hom ≫ (pasteNat (idNat u) n).hom =
      (pasteNat n (idNat w)).hom ≫ (ρ_ p ≪≫ (λ_ p).symm).hom ▷ w := by
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

end ChangeComparison

namespace ChangeComparison

variable {P : Type u₂} [Bicategory.{w₂, v₂} P] {Q : Type u₁} [Bicategory.{w₁, v₁} Q]

/-- A square pasted to the image of a pasting, read as a pasting to the images. -/
theorem square_bracketing (K : P ⥤ᵖ Q) {a b c a' b' c' : P} {x : a ⟶ b} {y : b ⟶ c}
    {x' : a' ⟶ b'} {y' : b' ⟶ c'} {h₀ : a ⟶ a'} {h₁ : b ⟶ b'} {h₂ : c ⟶ c'}
    (σ : x ≫ h₁ ≅ h₀ ≫ x') (τ : y ≫ h₂ ≅ h₁ ≫ y') {o o' : Q} {g : o ⟶ K.obj a}
    {g' : o' ⟶ K.obj a'} {T : o ⟶ o'} (S : g ≫ K.map h₀ ≅ T ≫ g') :
    (sqVPaste S (K.mapSquare (sqVPaste σ τ))).hom ≫
        T ◁ (g' ◁ (K.mapComp x' y').hom ≫ (α_ _ _ _).inv) =
      (g ◁ (K.mapComp x y).hom ≫ (α_ _ _ _).inv) ▷ K.map h₂ ≫
        (sqVPaste (sqVPaste S (K.mapSquare σ)) (K.mapSquare τ)).hom := by
  have h := (LegsComm.refl S).sqVPaste
    (LegsComm.inv (K.mapComp x y).symm (K.mapComp x' y').symm (K.mapSquare_sqVPaste σ τ))
  unfold LegsComm at h
  simp only [id_whiskerRight, Category.id_comp, Iso.symm_inv] at h
  have e : (sqVPaste (sqVPaste S (K.mapSquare σ)) (K.mapSquare τ)).hom =
      (α_ g (K.map x) (K.map y)).hom ▷ K.map h₂ ≫
        (sqVPaste S (sqVPaste (K.mapSquare σ) (K.mapSquare τ))).hom ≫
        T ◁ (α_ g' (K.map x') (K.map y')).inv := by
    simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  rw [e, comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc, reassoc_of% h,
    whiskerLeft_comp]

end ChangeComparison

/-- The action on a change of the second variable that ends in an inverse. -/
theorem ActionData.map₂_comp_inv_actHomIso {C : Type u₁} [Bicategory.{w₁, v₁} C]
    {MC : MonoidalBicategory C} {N : Type u₂} [Bicategory.{w₂, v₂} N] (A : ActionData MC N)
    (c : C) {m m' : N} {f g h : m ⟶ m'} (a : f ⟶ h) (e : g ≅ h) :
    A.act.map₂ (f := 𝟙 c ×ₘ f) (g := 𝟙 c ×ₘ g) (𝟙 (𝟙 c) ×ₘ (a ≫ e.inv)) ≫
        (A.actHomIso (Iso.refl (𝟙 c)) e).hom = A.act.map₂ (𝟙 (𝟙 c) ×ₘ a) := by
  simp only [actHomIso, PrelaxFunctor.map₂Iso_hom, ← PrelaxFunctor.map₂_comp]
  exact congrArg A.act.map₂ (Prod.ext (Category.comp_id _)
    ((Category.assoc _ _ _).trans (by simp)))

namespace ModuleTwoFunctor

open ModuleTwoFunctorData ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P] {Q : Type u₅} [Bicategory.{w₅, v₅} Q]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  {R : ModuleTwoCategory MC Q}

/-- Restricting along a composite and restricting twice. -/
theorem preComparison_bracketing (E : ModuleTwoFunctor A B) (F : ModuleTwoFunctor B D)
    {G G' : ModuleTwoFunctor D R} (υ : Transformation G G') (c : C) (m : M) :
    (preComparison (E.comp F) υ c m).hom ≫
        R.actHom (𝟙 c) (υ.trans.app (F.obj (E.obj m))) ◁ (assocχIso E F G' c m).hom =
      (assocχIso E F G c m).hom ▷ υ.trans.app (F.obj (E.obj (A.actObj c m))) ≫
        (preComparison E (Transformation.preWhisker F υ) c m).hom := by
  let x := F.χApp c (E.obj m)
  let y := F.map (E.χApp c m)
  let g := G.χApp c (F.obj (E.obj m))
  let g' := G'.χApp c (F.obj (E.obj m))
  let t := υ.trans.app (F.obj (E.obj (A.actObj c m)))
  let T₀ := R.actHom (𝟙 c) (υ.trans.app (F.obj (E.obj m)))
  let κ : g ≫ υ.trans.app (D.actObj c (F.obj (E.obj m))) ⟶ T₀ ≫ g' :=
    (υ.comparison c (F.obj (E.obj m))).hom
  change ((α_ g (G.map (x ≫ y)) t).hom ≫ g ◁ (υ.trans.naturality (x ≫ y)).hom ≫ (α_ _ _ _).inv ≫
      κ ▷ G'.map (x ≫ y) ≫ (α_ _ _ _).hom) ≫
      T₀ ◁ (g' ◁ (G'.mapComp x y).hom ≫ (α_ _ _ _).inv) =
    (g ◁ (G.mapComp x y).hom ≫ (α_ _ _ _).inv) ▷ t ≫
      (α_ (g ≫ G.map x) (G.map y) t).hom ≫ (g ≫ G.map x) ◁ (υ.trans.naturality y).hom ≫
        (α_ _ _ _).inv ≫ ((α_ g (G.map x) _).hom ≫ g ◁ (υ.trans.naturality x).hom ≫
          (α_ _ _ _).inv ≫ κ ▷ G'.map x ≫ (α_ _ _ _).hom) ▷ G'.map y ≫ (α_ _ _ _).hom
  calc
    _ = 𝟙 _ ⊗≫ g ◁ (υ.trans.naturality (x ≫ y)).hom ⊗≫
          (κ ▷ G'.map (x ≫ y) ≫ (T₀ ≫ g') ◁ (G'.mapComp x y).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ g ◁ ((υ.trans.naturality (x ≫ y)).hom ≫ υ.trans.app _ ◁ (G'.mapComp x y).hom) ⊗≫
          κ ▷ (G'.map x ≫ G'.map y) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      rw [υ.trans.naturality_comp]; bicategory

/-- The image of a restriction and the restriction of an image. -/
theorem prePostComparison_bracketing (E : ModuleTwoFunctor A B) {F F' : ModuleTwoFunctor B D}
    (τ : Transformation F F') (G : ModuleTwoFunctor D R) (c : C) (m : M) :
    (postComparison (Transformation.preWhisker E τ) G c m).hom ≫
        R.actHom (𝟙 c) (G.map (τ.trans.app (E.obj m))) ◁ (assocχIso E F' G c m).hom =
      (assocχIso E F G c m).hom ▷ G.map (τ.trans.app (E.obj (A.actObj c m))) ≫
        (preComparison E (τ.postWhisker G) c m).hom :=
  ChangeComparison.square_bracketing G.toPseudofunctor (τ.comparison c (E.obj m))
    (τ.trans.naturality (E.χApp c m)) (G.χNat (𝟙 c) (τ.trans.app (E.obj m))).symm

/-- The comparison of an image, as pasted squares. -/
theorem postComparison_comp_eq {E E' : ModuleTwoFunctor A B} (σ : Transformation E E')
    (F : ModuleTwoFunctor B D) (G : ModuleTwoFunctor D R) (c : C) (m : M) :
    postComparison σ (F.comp G) c m =
      sqVPaste (sqVPaste (G.χNat (𝟙 c) (F.map (σ.trans.app m))).symm
          (G.toPseudofunctor.mapSquare (F.χNat (𝟙 c) (σ.trans.app m)).symm))
        (G.toPseudofunctor.mapSquare (F.toPseudofunctor.mapSquare (σ.comparison c m))) := by
  rw [Pseudofunctor.mapSquare_symm, ← SymBicatComp.comp_mapSquare]
  have h := (sqVPaste_symm (G.χNat (𝟙 c) (F.map (σ.trans.app m))).symm
    (G.toPseudofunctor.mapSquare (F.χNat (𝟙 c) (σ.trans.app m))).symm)
  rw [show sqVPaste (G.χNat (𝟙 c) (F.map (σ.trans.app m))).symm
      (G.toPseudofunctor.mapSquare (F.χNat (𝟙 c) (σ.trans.app m))).symm =
        (compχNat F G (𝟙 c) (σ.trans.app m)).symm from by
    rw [← Iso.symm_symm_eq (sqVPaste _ _), h]; rfl]
  rfl

/-- The image under a composite and the image of an image. -/
theorem postComparison_bracketing {E E' : ModuleTwoFunctor A B} (σ : Transformation E E')
    (F : ModuleTwoFunctor B D) (G : ModuleTwoFunctor D R) (c : C) (m : M) :
    (postComparison (σ.postWhisker F) G c m).hom ≫
        R.actHom (𝟙 c) (G.map (F.map (σ.trans.app m))) ◁ (assocχIso E' F G c m).hom =
      (assocχIso E F G c m).hom ▷ G.map (F.map (σ.trans.app (A.actObj c m))) ≫
        (postComparison σ (F.comp G) c m).hom := by
  rw [postComparison_comp_eq]
  exact ChangeComparison.square_bracketing G.toPseudofunctor
    (F.χNat (𝟙 c) (σ.trans.app m)).symm (F.toPseudofunctor.mapSquare (σ.comparison c m))
    (G.χNat (𝟙 c) (F.map (σ.trans.app m))).symm

end ModuleTwoFunctor

end HigherFusion
