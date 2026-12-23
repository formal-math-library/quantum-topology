import Canon.HigherFusion.FusionTwo.ModuleCells
import Canon.HigherFusion.FusionTwo.ModuleBicategory
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ActionSquares

/-!
# The interchange of module transformations

The naturality squares of a module transformation at the components of another one commute with
the comparisons of the two horizontal composites of these transformations.

## Main results

* `HigherFusion.naturality_hexagon`: naturality squares around a 2-cell of the source.
* `HigherFusion.ModuleTwoFunctor.interchange_mem`: the interchange is a module modification.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

section Hexagon

variable {B : Type u₂} [Bicategory.{w₂, v₂} B] {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- The naturality squares of a transformation around a square of its source. -/
theorem naturality_hexagon {G G' : B ⥤ᵖ D} (τ : G ⟶ G') {a b c d : B} {p : a ⟶ b} {q : b ⟶ d}
    {r : a ⟶ c} {s : c ⟶ d} (n : p ≫ q ≅ r ≫ s) :
    G.map p ◁ (τ.naturality q).hom ⊗≫ (τ.naturality p).hom ▷ G'.map q ⊗≫
        τ.app a ◁ (G'.mapSquare n).hom =
      𝟙 _ ⊗≫ (G.mapSquare n).hom ▷ τ.app d ⊗≫ G.map r ◁ (τ.naturality s).hom ⊗≫
        (τ.naturality r).hom ▷ G'.map s ⊗≫ 𝟙 _ := by
  have h₁ : LegsComm (sqVPaste (τ.naturality p) (τ.naturality q)) (τ.naturality (p ≫ q))
      (G.mapComp p q).inv (G'.mapComp p q).inv := τ.naturality_sqVPaste p q
  have h₂ : LegsComm (τ.naturality (p ≫ q)) (τ.naturality (r ≫ s)) (G.map₂ n.hom)
      (G'.map₂ n.hom) := τ.naturality_naturality n.hom
  have h₃ : LegsComm (sqVPaste (τ.naturality r) (τ.naturality s)) (τ.naturality (r ≫ s))
      (G.mapComp r s).inv (G'.mapComp r s).inv := τ.naturality_sqVPaste r s
  have h := (h₁.comp h₂).comp (LegsComm.inv (G.mapComp r s).symm (G'.mapComp r s).symm h₃)
  simp only [LegsComm, Iso.symm_inv, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom] at h
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (((α_ _ _ _).hom ≫ G.map p ◁ (τ.naturality q).hom ≫ (α_ _ _ _).inv ≫
          (τ.naturality p).hom ▷ G'.map q ≫ (α_ _ _ _).hom) ≫
          τ.app a ◁ (((G'.mapComp p q).inv ≫ G'.map₂ n.hom) ≫ (G'.mapComp r s).hom)) ⊗≫
          𝟙 _ := by
      bicategory
    _ = _ := by
      erw [← h]
      bicategory

end Hexagon

namespace ModuleTwoFunctor

open ModuleTwoFunctorData ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}

/-- The action on a naturality square, next to an identity square, is the square of the action
between merging cells. -/
theorem mergeRight_map₂ (D : ActionData MC P) (c : C) {m m' n n' : P} {u : m ⟶ n}
    {x' : n ⟶ n'} {x : m ⟶ m'} {v : m' ⟶ n'} (σ : u ≫ x' ≅ x ≫ v) :
    (D.mergeRight c u x').hom ≫ D.act.map₂ (𝟙 (𝟙 c) ×ₘ σ.hom) =
      (D.actNat (idNat (𝟙 c)) σ).hom ≫ (D.mergeRight c x v).hom := by
  simp only [ActionData.actNat, ActionData.mergeRight, ActionData.actComp, ActionData.actHomIso,
    Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc, ← PrelaxFunctor.map₂_comp]
  congr 2
  refine Prod.ext ?_ ?_
  · simp [idNat_id_eq_refl]
  · simp

/-- The naturality of a module transformation at the components of another one is a module
modification between the two horizontal composites. -/
theorem interchange_mem {F F' : ModuleTwoFunctor A B} {G G' : ModuleTwoFunctor B D}
    (σ : Transformation F F') (τ : Transformation G G') (c : C) (m : M) :
    compχApp F G c m ◁ (τ.trans.naturality (σ.trans.app (A.actObj c m))).hom ≫
        (pasteNat (preComparison F τ c m) (postComparison σ G' c m)).hom ≫
        (D.mergeRight c (τ.trans.app (F.obj m)) (G'.map (σ.trans.app m))).hom ▷
          compχApp F' G' c m =
      ((pasteNat (postComparison σ G c m) (preComparison F' τ c m)).hom ≫
        (D.mergeRight c (G.map (σ.trans.app m)) (τ.trans.app (F'.obj m))).hom ▷
          compχApp F' G' c m) ≫
        D.act.map₂ (𝟙 (𝟙 c) ×ₘ (τ.trans.naturality (σ.trans.app m)).hom) ▷
          compχApp F' G' c m := by
  have hn := naturality_hexagon τ.trans (σ.comparison c m)
  have hc := τ.comparison_naturality (𝟙 c) (σ.trans.app m)
  have hm := mergeRight_map₂ D.toActionData c (τ.trans.naturality (σ.trans.app m))
  have hU : G.χApp c (F.obj m) ◁
        (τ.trans.naturality (B.actHom (𝟙 c) (σ.trans.app m))).hom ⊗≫
      (τ.comparison c (F.obj m)).hom ▷ G'.map (B.actHom (𝟙 c) (σ.trans.app m)) ⊗≫
      D.actHom (𝟙 c) (τ.trans.app (F.obj m)) ◁ (G'.χNat (𝟙 c) (σ.trans.app m)).inv =
    𝟙 _ ⊗≫ (G.χNat (𝟙 c) (σ.trans.app m)).inv ▷ τ.trans.app (B.actObj c (F'.obj m)) ⊗≫
      D.actHom (𝟙 c) (G.map (σ.trans.app m)) ◁ (τ.comparison c (F'.obj m)).hom ⊗≫
      (D.actNat (idNat (𝟙 c)) (τ.trans.naturality (σ.trans.app m))).hom ▷
        G'.χApp c (F'.obj m) ⊗≫ 𝟙 _ := by
    simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
      at hc
    calc
      _ = 𝟙 _ ⊗≫ (G.χNat (𝟙 c) (σ.trans.app m)).inv ▷ τ.trans.app (B.actObj c (F'.obj m)) ⊗≫
            (((α_ _ _ _).inv ≫
              (G.χNat (𝟙 c) (σ.trans.app m)).hom ▷ τ.trans.app (B.actObj c (F'.obj m)) ≫
              (α_ _ _ _).hom ≫ G.χApp c (F.obj m) ◁
                  (τ.trans.naturality (B.actHom (𝟙 c) (σ.trans.app m))).hom ≫
              (α_ _ _ _).inv) ≫
                (τ.comparison c (F.obj m)).hom ▷ G'.map (B.actHom (𝟙 c) (σ.trans.app m))) ⊗≫
            D.actHom (𝟙 c) (τ.trans.app (F.obj m)) ◁ (G'.χNat (𝟙 c) (σ.trans.app m)).inv := by
        calc
          _ = 𝟙 _ ⊗≫ ((G.χNat (𝟙 c) (σ.trans.app m)).inv ≫
                (G.χNat (𝟙 c) (σ.trans.app m)).hom) ▷ τ.trans.app (B.actObj c (F'.obj m)) ⊗≫
                G.χApp c (F.obj m) ◁ (τ.trans.naturality (B.actHom (𝟙 c) (σ.trans.app m))).hom ⊗≫
                (τ.comparison c (F.obj m)).hom ▷ G'.map (B.actHom (𝟙 c) (σ.trans.app m)) ⊗≫
                D.actHom (𝟙 c) (τ.trans.app (F.obj m)) ◁
                  (G'.χNat (𝟙 c) (σ.trans.app m)).inv := by
            rw [Iso.inv_hom_id]; bicategory
          _ = _ := by bicategory
      _ = 𝟙 _ ⊗≫ (G.χNat (𝟙 c) (σ.trans.app m)).inv ▷ τ.trans.app (B.actObj c (F'.obj m)) ⊗≫
            D.actHom (𝟙 c) (G.map (σ.trans.app m)) ◁ (τ.comparison c (F'.obj m)).hom ⊗≫
            (D.actNat (idNat (𝟙 c)) (τ.trans.naturality (σ.trans.app m))).hom ▷
              G'.χApp c (F'.obj m) ⊗≫
            D.actHom (𝟙 c) (τ.trans.app (F.obj m)) ◁ ((G'.χNat (𝟙 c) (σ.trans.app m)).hom ≫
              (G'.χNat (𝟙 c) (σ.trans.app m)).inv) ⊗≫ 𝟙 _ := by
        rw [← hc]; bicategory
      _ = _ := by
        rw [Iso.hom_inv_id]; bicategory
  simp only [compχApp, postComparison, preComparison, pasteNat, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom]
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom] at hn
  calc
    _ = 𝟙 _ ⊗≫ G.χApp c (F.obj m) ◁ G.map (F.χApp c m) ◁
            (τ.trans.naturality (σ.trans.app (A.actObj c m))).hom ⊗≫
          G.χApp c (F.obj m) ◁ (τ.trans.naturality (F.χApp c m)).hom ▷
            G'.map (σ.trans.app (A.actObj c m)) ⊗≫
          ((τ.comparison c (F.obj m)).hom ▷
              (G'.map (F.χApp c m) ≫ G'.map (σ.trans.app (A.actObj c m))) ≫
            (D.actHom (𝟙 c) (τ.trans.app (F.obj m)) ≫ G'.χApp c (F.obj m)) ◁
              ((G'.mapComp _ _).inv ≫ G'.map₂ (σ.comparison c m).hom ≫ (G'.mapComp _ _).hom)) ⊗≫
          D.actHom (𝟙 c) (τ.trans.app (F.obj m)) ◁
            (G'.χNat (𝟙 c) (σ.trans.app m)).inv ▷ G'.map (F'.χApp c m) ⊗≫
          (D.mergeRight c (τ.trans.app (F.obj m)) (G'.map (σ.trans.app m))).hom ▷
            (G'.χApp c (F'.obj m) ≫ G'.map (F'.χApp c m)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ G.χApp c (F.obj m) ◁
            (G.map (F.χApp c m) ◁ (τ.trans.naturality (σ.trans.app (A.actObj c m))).hom ⊗≫
              (τ.trans.naturality (F.χApp c m)).hom ▷ G'.map (σ.trans.app (A.actObj c m)) ⊗≫
              τ.trans.app (B.actObj c (F.obj m)) ◁
                ((G'.mapComp _ _).inv ≫ G'.map₂ (σ.comparison c m).hom ≫
                  (G'.mapComp _ _).hom)) ⊗≫
          (τ.comparison c (F.obj m)).hom ▷ (G'.map (B.actHom (𝟙 c) (σ.trans.app m)) ≫ G'.map
              (F'.χApp c m)) ⊗≫
          D.actHom (𝟙 c) (τ.trans.app (F.obj m)) ◁
            (G'.χNat (𝟙 c) (σ.trans.app m)).inv ▷ G'.map (F'.χApp c m) ⊗≫
          (D.mergeRight c (τ.trans.app (F.obj m)) (G'.map (σ.trans.app m))).hom ▷
            (G'.χApp c (F'.obj m) ≫ G'.map (F'.χApp c m)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ G.χApp c (F.obj m) ◁
            (((G.mapComp _ _).inv ≫ G.map₂ (σ.comparison c m).hom ≫ (G.mapComp _ _).hom) ▷
                τ.trans.app (F'.obj (A.actObj c m)) ⊗≫
              G.map (B.actHom (𝟙 c) (σ.trans.app m)) ◁ (τ.trans.naturality (F'.χApp c m)).hom) ⊗≫
          (G.χApp c (F.obj m) ◁ (τ.trans.naturality (B.actHom (𝟙 c) (σ.trans.app m))).hom ⊗≫
            (τ.comparison c (F.obj m)).hom ▷ G'.map (B.actHom (𝟙 c) (σ.trans.app m)) ⊗≫
            D.actHom (𝟙 c) (τ.trans.app (F.obj m)) ◁
              (G'.χNat (𝟙 c) (σ.trans.app m)).inv) ▷ G'.map (F'.χApp c m) ⊗≫
          (D.mergeRight c (τ.trans.app (F.obj m)) (G'.map (σ.trans.app m))).hom ▷
            (G'.χApp c (F'.obj m) ≫ G'.map (F'.χApp c m)) ⊗≫ 𝟙 _ := by
      rw [hn]; bicategory
    _ = 𝟙 _ ⊗≫ G.χApp c (F.obj m) ◁
            ((G.mapComp _ _).inv ≫ G.map₂ (σ.comparison c m).hom ≫ (G.mapComp _ _).hom) ▷
              τ.trans.app (F'.obj (A.actObj c m)) ⊗≫
          ((G.χApp c (F.obj m) ≫ G.map (B.actHom (𝟙 c) (σ.trans.app m))) ◁
              (τ.trans.naturality (F'.χApp c m)).hom ≫
            (G.χNat (𝟙 c) (σ.trans.app m)).inv ▷
              (τ.trans.app (B.actObj c (F'.obj m)) ≫ G'.map (F'.χApp c m))) ⊗≫
          D.actHom (𝟙 c) (G.map (σ.trans.app m)) ◁
            (τ.comparison c (F'.obj m)).hom ▷ G'.map (F'.χApp c m) ⊗≫
          ((D.actNat (idNat (𝟙 c)) (τ.trans.naturality (σ.trans.app m))).hom ≫
            (D.mergeRight c (τ.trans.app (F.obj m)) (G'.map (σ.trans.app m))).hom) ▷
            (G'.χApp c (F'.obj m) ≫ G'.map (F'.χApp c m)) ⊗≫ 𝟙 _ := by
      rw [hU]; bicategory
    _ = _ := by
      rw [← hm, whisker_exchange]; bicategory

end ModuleTwoFunctor

end HigherFusion
