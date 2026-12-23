/-
Exchanged squares at a composite of two homomorphisms.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassNatural

/-!
# Pasting exchanged squares

A homomorphism `Y` is exchanged with homomorphisms `G` and `F`. The square that relates the two
exchanges is inverted when it is read as a comparison. If it is pasted from such squares at two
factors, then so is its inverse.

* `FurtherProofs.EmergentFermions.core_passAssociative_iff`: the inverse squares are pasted if and
  only if the squares are.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open CategoryTheory.Pseudofunctor (OverCell)
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {E : Type u₁} [Bicategory.{w₁, v₁} E]
  {Y : D ⥤ᵖ E} {G F : E ⥤ᵖ E} {p₀ p₁ p₂ p₃ r₀ r₁ r₂ : E} {X₀ X₁ X₂ : D} {a : p₀ ⟶ p₁} {b : p₁ ⟶ p₂}
  {g₀ : G.obj p₂ ⟶ Y.obj X₀} {c : G.obj p₁ ⟶ Y.obj X₀} {yh : p₂ ⟶ p₃} {g₂ : G.obj p₃ ⟶ Y.obj X₁}
  {gt : X₀ ⟶ X₁} {tg : X₁ ⟶ X₂} {t : X₀ ⟶ X₂} {τ : p₀ ⟶ F.obj r₀} {h : r₀ ⟶ r₁}
  {f₁ : F.obj r₁ ⟶ p₃} {τ' : G.obj (F.obj r₀) ⟶ F.obj (G.obj r₀)}
  {τ'' : G.obj (F.obj r₁) ⟶ F.obj (G.obj r₁)} {g₁ : G.obj r₁ ⟶ r₂} {w : F.obj r₂ ⟶ Y.obj X₂}
  {d : G.obj r₀ ⟶ r₂} {t' : G.obj p₀ ⟶ F.obj (G.obj r₀)}

/-- The inverse squares at a composite are pasted from those at the factors if the squares are. -/
theorem core_passAssociative (sF : c ≅ G.map b ≫ g₀) (νg : G.map yh ≫ g₂ ≅ g₀ ≫ Y.map gt)
    (σ : t ≅ gt ≫ tg) (νt : G.map (F.map h) ≫ τ'' ≅ τ' ≫ F.map (G.map h)) (s₀ : d ≅ G.map h ≫ g₁)
    (σ' : t' ≅ G.map τ ≫ τ') (pGH : t' ≫ F.map d ≫ w ≅ (G.map a ≫ c) ≫ Y.map t)
    (pH : τ ≫ F.map h ≫ f₁ ≅ (a ≫ b) ≫ yh) (pG : τ'' ≫ F.map g₁ ≫ w ≅ (G.map f₁ ≫ g₂) ≫ Y.map tg)
    (h₀ : Y.OverCell
      (Bicategory.conjSquare pGH (whiskerLeftIso (G.map a) sF ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (G.mapComp a b).symm g₀) (whiskerRightIso (F.map₂Iso s₀) w))
      (Y.compOver (CategoryTheory.Bicategory.pasteNat (G.mapSquare pH) νg)
        (Bicategory.conjSquare (CategoryTheory.Bicategory.pasteNat νt.symm pG)
          ((α_ _ _ _).symm ≪≫ whiskerRightIso (G.mapComp (F.map h) f₁).symm g₂)
          ((α_ _ _ _).symm ≪≫ whiskerRightIso (F.mapComp (G.map h) g₁).symm w))) σ'.hom σ.hom) :
    SquareComm (invertSquare pGH)
      (CategoryTheory.Bicategory.pasteNat (G.mapSquare (invertSquare pH)) (invertSquare pG))
      (splitComposite (F := F) s₀ σ' νt (G.mapComp τ (F.map h)).symm).hom
      (splitComposite (F := Y) σ sF νg (G.mapComp b yh).symm).hom := by
  have hN : (G.mapSquare (invertSquare pH)).inv =
      (G.mapComp τ (F.map h)).hom ▷ G.map f₁ ≫ (α_ _ _ _).hom ≫
        G.map τ ◁ (G.mapComp (F.map h) f₁).inv ≫ (G.mapSquare pH).hom ≫
          (G.mapComp a b).hom ▷ G.map yh ≫ (α_ _ _ _).hom ≫ G.map a ◁ (G.mapComp b yh).inv := by
    simp only [Pseudofunctor.mapSquare, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
      PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
      Pseudofunctor.map₂_associator, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hT : (CategoryTheory.Bicategory.pasteNat (G.mapSquare (invertSquare pH))
      (invertSquare pG)).inv = 𝟙 _ ⊗≫ G.map (τ ≫ F.map h) ◁ pG.hom ⊗≫
        (G.mapSquare (invertSquare pH)).inv ▷ (g₂ ≫ Y.map tg) ⊗≫ 𝟙 _ := by
    simp only [CategoryTheory.Bicategory.pasteNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv,
      whiskerLeftIso_inv]
    bicategory
  unfold OverCell LegsComm at h₀
  have h₁ : pGH.hom ≫ (G.map a ◁ sF.hom ≫ (α_ _ _ _).inv ≫ (G.mapComp a b).inv ▷ g₀) ▷ Y.map t ≫
      (G.map (a ≫ b) ≫ g₀) ◁ Y.map₂ σ.hom = t' ◁ F.map₂ s₀.hom ▷ w ≫ σ'.hom ▷ _ ≫
        (Y.compOver (CategoryTheory.Bicategory.pasteNat (G.mapSquare pH) νg)
          (Bicategory.conjSquare (CategoryTheory.Bicategory.pasteNat νt.symm pG)
            ((α_ _ _ _).symm ≪≫ whiskerRightIso (G.mapComp (F.map h) f₁).symm g₂)
            ((α_ _ _ _).symm ≪≫ whiskerRightIso (F.mapComp (G.map h) g₁).symm w))).hom := by
    rw [h₀]
    simp only [Bicategory.conjSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Category.assoc, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv]
    rw [← Bicategory.whiskerLeft_comp_assoc t', ← comp_whiskerRight, ← F.map₂_comp, Iso.hom_inv_id,
      F.map₂_id, id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp]
  unfold SquareComm
  rw [← cancel_epi (invertSquare pGH).inv, ← cancel_mono (CategoryTheory.Bicategory.pasteNat
    (G.mapSquare (invertSquare pH)) (invertSquare pG)).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Category.comp_id]
  rw [hT, hN]
  simp only [Pseudofunctor.compOver, sqVPaste, CategoryTheory.Bicategory.pasteNat,
    Bicategory.conjSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, Category.assoc] at h₁
  simp only [splitComposite, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom]
  generalize (G.mapSquare pH).hom = N at *
  calc
    _ = 𝟙 _ ⊗≫ pGH.hom ⊗≫ G.map a ◁ sF.hom ▷ Y.map t ⊗≫
          ((G.mapComp a b).inv ≫ (G.mapComp a b).hom) ▷ (g₀ ≫ Y.map t) ⊗≫
          G.map a ◁ G.map b ◁ g₀ ◁ Y.map₂ σ.hom ⊗≫
          G.map a ◁ G.map b ◁ g₀ ◁ (Y.mapComp gt tg).hom ⊗≫
          G.map a ◁ G.map b ◁ νg.inv ▷ Y.map tg ⊗≫
          G.map a ◁ (G.mapComp b yh).inv ▷ (g₂ ≫ Y.map tg) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ pGH.hom ⊗≫ G.map a ◁ sF.hom ▷ Y.map t ⊗≫ (G.mapComp a b).inv ▷ (g₀ ≫ Y.map t) ⊗≫
          ((G.mapComp a b).hom ▷ (g₀ ≫ Y.map t) ≫ (G.map a ≫ G.map b) ◁ (g₀ ◁ Y.map₂ σ.hom)) ⊗≫
          G.map a ◁ G.map b ◁ g₀ ◁ (Y.mapComp gt tg).hom ⊗≫
          G.map a ◁ G.map b ◁ νg.inv ▷ Y.map tg ⊗≫
          G.map a ◁ (G.mapComp b yh).inv ▷ (g₂ ≫ Y.map tg) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (pGH.hom ≫ (G.map a ◁ sF.hom ≫ (α_ (G.map a) (G.map b) g₀).inv ≫
            (G.mapComp a b).inv ▷ g₀) ▷ Y.map t ≫ (G.map (a ≫ b) ≫ g₀) ◁ Y.map₂ σ.hom) ⊗≫
          (G.mapComp a b).hom ▷ (g₀ ≫ Y.map (gt ≫ tg)) ⊗≫
          G.map a ◁ G.map b ◁ g₀ ◁ (Y.mapComp gt tg).hom ⊗≫
          G.map a ◁ G.map b ◁ νg.inv ▷ Y.map tg ⊗≫
          G.map a ◁ (G.mapComp b yh).inv ▷ (g₂ ≫ Y.map tg) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (t' ◁ F.map₂ s₀.hom ▷ w ≫ σ'.hom ▷ (F.map (G.map h ≫ g₁) ≫ w)) ⊗≫
          G.map τ ◁ τ' ◁ (F.mapComp (G.map h) g₁).hom ▷ w ⊗≫ G.map τ ◁ νt.inv ▷ (F.map g₁ ≫ w) ⊗≫
          G.map τ ◁ G.map (F.map h) ◁ pG.hom ⊗≫
          G.map τ ◁ (G.mapComp (F.map h) f₁).inv ▷ (g₂ ≫ Y.map tg) ⊗≫
          N ▷ (g₂ ≫ Y.map tg) ⊗≫ G.map (a ≫ b) ◁ νg.hom ▷ Y.map tg ⊗≫
          (G.map (a ≫ b) ◁ (g₀ ◁ (Y.mapComp gt tg).inv) ≫
            (G.mapComp a b).hom ▷ (g₀ ≫ Y.map (gt ≫ tg))) ⊗≫
          G.map a ◁ G.map b ◁ g₀ ◁ (Y.mapComp gt tg).hom ⊗≫
          G.map a ◁ G.map b ◁ νg.inv ▷ Y.map tg ⊗≫
          G.map a ◁ (G.mapComp b yh).inv ▷ (g₂ ≫ Y.map tg) ⊗≫ 𝟙 _ := by
      rw [h₁]
      bicategory
    _ = 𝟙 _ ⊗≫ (t' ◁ F.map₂ s₀.hom ▷ w ≫ σ'.hom ▷ (F.map (G.map h ≫ g₁) ≫ w)) ⊗≫
          G.map τ ◁ τ' ◁ (F.mapComp (G.map h) g₁).hom ▷ w ⊗≫ G.map τ ◁ νt.inv ▷ (F.map g₁ ≫ w) ⊗≫
          G.map τ ◁ G.map (F.map h) ◁ pG.hom ⊗≫
          G.map τ ◁ (G.mapComp (F.map h) f₁).inv ▷ (g₂ ≫ Y.map tg) ⊗≫
          N ▷ (g₂ ≫ Y.map tg) ⊗≫ (G.map (a ≫ b) ◁ (νg.hom ▷ Y.map tg) ≫
            (G.mapComp a b).hom ▷ ((g₀ ≫ Y.map gt) ≫ Y.map tg)) ⊗≫
          G.map a ◁ G.map b ◁ g₀ ◁ ((Y.mapComp gt tg).inv ≫ (Y.mapComp gt tg).hom) ⊗≫
          G.map a ◁ G.map b ◁ νg.inv ▷ Y.map tg ⊗≫
          G.map a ◁ (G.mapComp b yh).inv ▷ (g₂ ≫ Y.map tg) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange (G.mapComp a b).hom (g₀ ◁ (Y.mapComp gt tg).inv)]
      bicategory
    _ = 𝟙 _ ⊗≫ (t' ◁ F.map₂ s₀.hom ▷ w ≫ σ'.hom ▷ (F.map (G.map h ≫ g₁) ≫ w)) ⊗≫
          G.map τ ◁ τ' ◁ (F.mapComp (G.map h) g₁).hom ▷ w ⊗≫ G.map τ ◁ νt.inv ▷ (F.map g₁ ≫ w) ⊗≫
          G.map τ ◁ G.map (F.map h) ◁ pG.hom ⊗≫
          G.map τ ◁ (G.mapComp (F.map h) f₁).inv ▷ (g₂ ≫ Y.map tg) ⊗≫
          N ▷ (g₂ ≫ Y.map tg) ⊗≫ (G.mapComp a b).hom ▷ (G.map yh ≫ g₂ ≫ Y.map tg) ⊗≫
          G.map a ◁ G.map b ◁ (νg.hom ≫ νg.inv) ▷ Y.map tg ⊗≫
          G.map a ◁ (G.mapComp b yh).inv ▷ (g₂ ≫ Y.map tg) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange (G.mapComp a b).hom (νg.hom ▷ Y.map tg), Iso.inv_hom_id]
      bicategory
    _ = 𝟙 _ ⊗≫ σ'.hom ▷ (F.map d ≫ w) ⊗≫ G.map τ ◁ τ' ◁ F.map₂ s₀.hom ▷ w ⊗≫
          G.map τ ◁ τ' ◁ (F.mapComp (G.map h) g₁).hom ▷ w ⊗≫ G.map τ ◁ νt.inv ▷ (F.map g₁ ≫ w) ⊗≫
          ((G.mapComp τ (F.map h)).inv ≫ (G.mapComp τ (F.map h)).hom) ▷ (τ'' ≫ F.map g₁ ≫ w) ⊗≫
          G.map τ ◁ G.map (F.map h) ◁ pG.hom ⊗≫
          G.map τ ◁ (G.mapComp (F.map h) f₁).inv ▷ (g₂ ≫ Y.map tg) ⊗≫
          N ▷ (g₂ ≫ Y.map tg) ⊗≫ (G.mapComp a b).hom ▷ (G.map yh ≫ g₂ ≫ Y.map tg) ⊗≫
          G.map a ◁ (G.mapComp b yh).inv ▷ (g₂ ≫ Y.map tg) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange σ'.hom (F.map₂ s₀.hom ▷ w), Iso.hom_inv_id, Iso.inv_hom_id]
      bicategory
    _ = 𝟙 _ ⊗≫ σ'.hom ▷ (F.map d ≫ w) ⊗≫ G.map τ ◁ τ' ◁ F.map₂ s₀.hom ▷ w ⊗≫
          G.map τ ◁ τ' ◁ (F.mapComp (G.map h) g₁).hom ▷ w ⊗≫ G.map τ ◁ νt.inv ▷ (F.map g₁ ≫ w) ⊗≫
          (G.mapComp τ (F.map h)).inv ▷ (τ'' ≫ F.map g₁ ≫ w) ⊗≫
          ((G.mapComp τ (F.map h)).hom ▷ (τ'' ≫ F.map g₁ ≫ w) ≫
            (G.map τ ≫ G.map (F.map h)) ◁ pG.hom) ⊗≫
          G.map τ ◁ (G.mapComp (F.map h) f₁).inv ▷ (g₂ ≫ Y.map tg) ⊗≫
          N ▷ (g₂ ≫ Y.map tg) ⊗≫ (G.mapComp a b).hom ▷ (G.map yh ≫ g₂ ≫ Y.map tg) ⊗≫
          G.map a ◁ (G.mapComp b yh).inv ▷ (g₂ ≫ Y.map tg) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [← whisker_exchange (G.mapComp τ (F.map h)).hom pG.hom]
      bicategory

/-- Over any square lies a square with given ends. -/
theorem exists_overCell_conj {z w : E} {X Z : D} {e e₂ : z ⟶ Y.obj X} {e' e₂' : w ⟶ Y.obj Z}
    {u v : z ⟶ w} {p q : X ⟶ Z} (K : v ≫ e₂' ≅ e₂ ≫ Y.map q) (σ' : u ≅ v) (σ : p ≅ q) (L : e ≅ e₂)
    (R : e' ≅ e₂') : ∃ n : u ≫ e' ≅ e ≫ Y.map p,
      Y.OverCell (Bicategory.conjSquare n L R) K σ'.hom σ.hom := by
  have hσ : e ◁ Y.map₂ σ.inv ≫ e ◁ Y.map₂ σ.hom = 𝟙 _ := by
    rw [← Bicategory.whiskerLeft_comp, ← Y.map₂_comp, Iso.inv_hom_id, Y.map₂_id,
      Bicategory.whiskerLeft_id]
  refine ⟨whiskerRightIso σ' e' ≪≫ whiskerLeftIso v R ≪≫ K ≪≫ whiskerRightIso L.symm _ ≪≫
    whiskerLeftIso e (Y.map₂Iso σ.symm), ?_⟩
  simp only [OverCell, LegsComm, Bicategory.conjSquare, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [← whisker_exchange L.hom, ← whisker_exchange_assoc, reassoc_of% hσ, inv_hom_whiskerRight,
    Category.comp_id, Bicategory.whiskerLeft_inv_hom_assoc]

/-- The squares at a composite are pasted if and only if the inverse squares are. -/
theorem core_passAssociative_iff (sF : c ≅ G.map b ≫ g₀) (νg : G.map yh ≫ g₂ ≅ g₀ ≫ Y.map gt)
    (σ : t ≅ gt ≫ tg) (νt : G.map (F.map h) ≫ τ'' ≅ τ' ≫ F.map (G.map h)) (s₀ : d ≅ G.map h ≫ g₁)
    (σ' : t' ≅ G.map τ ≫ τ') (pGH : t' ≫ F.map d ≫ w ≅ (G.map a ≫ c) ≫ Y.map t)
    (pH : τ ≫ F.map h ≫ f₁ ≅ (a ≫ b) ≫ yh)
    (pG : τ'' ≫ F.map g₁ ≫ w ≅ (G.map f₁ ≫ g₂) ≫ Y.map tg) :
    Y.OverCell
      (Bicategory.conjSquare pGH (whiskerLeftIso (G.map a) sF ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (G.mapComp a b).symm g₀) (whiskerRightIso (F.map₂Iso s₀) w))
      (Y.compOver (CategoryTheory.Bicategory.pasteNat (G.mapSquare pH) νg)
        (Bicategory.conjSquare (CategoryTheory.Bicategory.pasteNat νt.symm pG)
          ((α_ _ _ _).symm ≪≫ whiskerRightIso (G.mapComp (F.map h) f₁).symm g₂)
          ((α_ _ _ _).symm ≪≫ whiskerRightIso (F.mapComp (G.map h) g₁).symm w))) σ'.hom σ.hom ↔
    SquareComm (invertSquare pGH)
      (CategoryTheory.Bicategory.pasteNat (G.mapSquare (invertSquare pH)) (invertSquare pG))
      (splitComposite (F := F) s₀ σ' νt (G.mapComp τ (F.map h)).symm).hom
      (splitComposite (F := Y) σ sF νg (G.mapComp b yh).symm).hom := by
  refine ⟨core_passAssociative sF νg σ νt s₀ σ' pGH pH pG, fun H ↦ ?_⟩
  obtain ⟨q, hq⟩ := exists_overCell_conj (Y.compOver
    (CategoryTheory.Bicategory.pasteNat (G.mapSquare pH) νg)
    (Bicategory.conjSquare (CategoryTheory.Bicategory.pasteNat νt.symm pG)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (G.mapComp (F.map h) f₁).symm g₂)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (F.mapComp (G.map h) g₁).symm w))) σ' σ
    (whiskerLeftIso (G.map a) sF ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (G.mapComp a b).symm g₀)
    (whiskerRightIso (F.map₂Iso s₀) w)
  have e : invertSquare q = invertSquare pGH :=
    Iso.ext ((cancel_mono _).1 ((core_passAssociative sF νg σ νt s₀ σ' q pH pG hq).symm.trans H))
  obtain rfl : q = pGH := Iso.ext (by simpa [invertSquare] using congrArg Iso.inv e)
  exact hq

end FurtherProofs.EmergentFermions
