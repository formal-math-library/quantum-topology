/-
Pasted squares over a homomorphism of bicategories with their sides exchanged.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.UnderSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassNatural

/-!
# Pasted squares with their sides exchanged

Two squares that exchange 1-morphisms with a homomorphism `T` of bicategories are pasted, after
the image of one of them under a homomorphism `X`. The squares with exchanged sides can be pasted
as well, over a homomorphism `G`. The results correspond.

* `FurtherProofs.EmergentFermions.pasteUnturned`,
  `FurtherProofs.EmergentFermions.pasteTurned`: the pasted squares.
* `FurtherProofs.EmergentFermions.legsComm_pasteTurned`: a square that is pasted in the first way
  is pasted in the second, with its sides exchanged.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory FarTopology.Fusion
open CategoryTheory.Bicategory (pasteNat sqVPaste)
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {E : Type u₁} [Bicategory.{w₁, v₁} E]

/-- The inverse of the image of a square with its sides exchanged. -/
theorem core_mapInvertSquare (X : E ⥤ᵖ E) {a b c a' b' c' : E} {l : a ⟶ c} {r : c ⟶ b} {v : a ⟶ a'}
    {p : b ⟶ b'} {l' : a' ⟶ c'} {r' : c' ⟶ b'} (q : v ≫ l' ≫ r' ≅ (l ≫ r) ≫ p) :
    (X.mapSquare (invertSquare q)).inv =
      (X.mapComp v l').hom ▷ X.map r' ≫ (α_ _ _ _).hom ≫ X.map v ◁ (X.mapComp l' r').inv ≫
        (X.mapSquare q).hom ≫ (X.mapComp l r).hom ▷ X.map p ≫ (α_ _ _ _).hom ≫
          X.map l ◁ (X.mapComp r p).inv := by
  simp only [Pseudofunctor.mapSquare, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_associator, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

variable {T : D ⥤ᵖ E} {G X : E ⥤ᵖ E} {yt y' y'' : E} {d₀ d₁ d₂ d₃ e₀ e₁ e₂ : D}
  {cY : yt ⟶ T.obj d₀} {τ : G.obj yt ⟶ y'} {yg : y' ⟶ y''} {cY' : y'' ⟶ T.obj d₁}
  {g₀ : G.obj (T.obj d₀) ⟶ T.obj e₀} {s : e₀ ⟶ d₁} {cX : X.obj (T.obj d₀) ⟶ T.obj d₂}
  {t₁ : G.obj (X.obj yt) ⟶ X.obj (G.obj yt)}
  {t₂ : G.obj (X.obj (T.obj d₀)) ⟶ X.obj (G.obj (T.obj d₀))} {x₁ : X.obj (T.obj e₀) ⟶ T.obj e₁}
  {g₁ : G.obj (T.obj d₂) ⟶ T.obj e₂} {s' : e₂ ⟶ e₁} {x₂ : X.obj (T.obj d₁) ⟶ T.obj d₃}
  {xs : e₁ ⟶ d₃}

/-- The squares with exchanged sides, pasted. -/
def pasteTurned (pY : τ ≫ yg ≫ cY' ≅ (G.map cY ≫ g₀) ≫ T.map s)
    (pX : t₂ ≫ X.map g₀ ≫ x₁ ≅ (G.map cX ≫ g₁) ≫ T.map s')
    (ν : G.map (X.map cY) ≫ t₂ ≅ t₁ ≫ X.map (G.map cY)) (κ : X.map (T.map s) ≫ x₂ ≅ x₁ ≫ T.map xs) :
    G.map (X.map cY ≫ cX) ≫ g₁ ≫ T.map (s' ≫ xs) ≅
      ((t₁ ≫ X.map τ) ≫ X.map yg) ≫ X.map cY' ≫ x₂ :=
  Bicategory.conjSquare (underComp G (pasteNat ν (X.mapSquare (invertSquare pY)))
      (Bicategory.conjSquare (pasteNat (invertSquare pX) κ.symm)
        (whiskerLeftIso t₂ (X.mapComp g₀ (T.map s)) ≪≫ (α_ _ _ _).symm).symm
        (whiskerLeftIso g₁ (T.mapComp s' xs) ≪≫ (α_ _ _ _).symm).symm))
    (whiskerLeftIso t₁ (X.mapComp τ yg) ≪≫ (α_ _ _ _).symm) (Iso.refl _)

/-- The squares, pasted. -/
def pasteUnturned (pY : τ ≫ yg ≫ cY' ≅ (G.map cY ≫ g₀) ≫ T.map s)
    (pX : t₂ ≫ X.map g₀ ≫ x₁ ≅ (G.map cX ≫ g₁) ≫ T.map s')
    (ν : G.map (X.map cY) ≫ t₂ ≅ t₁ ≫ X.map (G.map cY)) (κ : X.map (T.map s) ≫ x₂ ≅ x₁ ≫ T.map xs) :
    (t₁ ≫ X.map τ) ≫ X.map (yg ≫ cY') ≫ x₂ ≅
      (G.map (X.map cY ≫ cX) ≫ g₁) ≫ T.map (s' ≫ xs) :=
  T.compOver (Bicategory.conjSquare (pasteNat ν.symm pX)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (G.mapComp (X.map cY) cX).symm g₁)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (X.mapComp (G.map cY) g₀).symm x₁))
    (pasteNat (X.mapSquare pY) κ)

/-- The two pasted squares are inverse to one another, up to regrouping. -/
theorem core_pasteTurned_inv (pY : τ ≫ yg ≫ cY' ≅ (G.map cY ≫ g₀) ≫ T.map s)
    (pX : t₂ ≫ X.map g₀ ≫ x₁ ≅ (G.map cX ≫ g₁) ≫ T.map s')
    (ν : G.map (X.map cY) ≫ t₂ ≅ t₁ ≫ X.map (G.map cY)) (κ : X.map (T.map s) ≫ x₂ ≅ x₁ ≫ T.map xs) :
    (pasteTurned pY pX ν κ).inv = 𝟙 _ ⊗≫ (t₁ ≫ X.map τ) ◁ (X.mapComp yg cY').inv ▷ x₂ ⊗≫
      (pasteUnturned pY pX ν κ).hom ⊗≫ 𝟙 _ := by
  have h := core_mapInvertSquare X pY
  simp only [pasteTurned, pasteUnturned, underComp, Pseudofunctor.compOver, sqVPaste, pasteNat,
    Bicategory.conjSquare, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, h]
  generalize (X.mapSquare pY).hom = S
  calc
    _ = 𝟙 _ ⊗≫ t₁ ◁ ((X.mapComp τ yg).inv ≫ (X.mapComp τ yg).hom) ▷ (X.map cY' ≫ x₂) ⊗≫
          (t₁ ≫ X.map τ) ◁ (X.mapComp yg cY').inv ▷ x₂ ⊗≫ t₁ ◁ S ▷ x₂ ⊗≫
          t₁ ◁ (X.mapComp (G.map cY) g₀).hom ▷ (X.map (T.map s) ≫ x₂) ⊗≫
          ((t₁ ≫ X.map (G.map cY)) ◁ (X.mapComp g₀ (T.map s)).inv ≫
            ν.inv ▷ X.map (g₀ ≫ T.map s)) ▷ x₂ ⊗≫
          G.map (X.map cY) ◁ t₂ ◁ (X.mapComp g₀ (T.map s)).hom ▷ x₂ ⊗≫
          G.map (X.map cY) ◁ t₂ ◁ X.map g₀ ◁ κ.hom ⊗≫ G.map (X.map cY) ◁ pX.hom ▷ T.map xs ⊗≫
          (G.map (X.map cY) ≫ G.map cX) ◁ g₁ ◁ (T.mapComp s' xs).inv ⊗≫
          (G.mapComp (X.map cY) cX).inv ▷ (g₁ ≫ T.map (s' ≫ xs)) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (t₁ ≫ X.map τ) ◁ (X.mapComp yg cY').inv ▷ x₂ ⊗≫ t₁ ◁ S ▷ x₂ ⊗≫
          t₁ ◁ (X.mapComp (G.map cY) g₀).hom ▷ (X.map (T.map s) ≫ x₂) ⊗≫
          ν.inv ▷ (X.map g₀ ≫ X.map (T.map s)) ▷ x₂ ⊗≫
          G.map (X.map cY) ◁ t₂ ◁ ((X.mapComp g₀ (T.map s)).inv ≫
            (X.mapComp g₀ (T.map s)).hom) ▷ x₂ ⊗≫
          G.map (X.map cY) ◁ t₂ ◁ X.map g₀ ◁ κ.hom ⊗≫ G.map (X.map cY) ◁ pX.hom ▷ T.map xs ⊗≫
          ((G.map (X.map cY) ≫ G.map cX) ◁ (g₁ ◁ (T.mapComp s' xs).inv) ≫
            (G.mapComp (X.map cY) cX).inv ▷ (g₁ ≫ T.map (s' ≫ xs))) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ (t₁ ≫ X.map τ) ◁ (X.mapComp yg cY').inv ▷ x₂ ⊗≫ t₁ ◁ S ▷ x₂ ⊗≫
          t₁ ◁ (X.mapComp (G.map cY) g₀).hom ▷ (X.map (T.map s) ≫ x₂) ⊗≫
          (ν.inv ▷ (X.map g₀ ≫ X.map (T.map s) ≫ x₂) ≫
            (G.map (X.map cY) ≫ t₂) ◁ X.map g₀ ◁ κ.hom) ⊗≫
          G.map (X.map cY) ◁ pX.hom ▷ T.map xs ⊗≫
          (G.mapComp (X.map cY) cX).inv ▷ (g₁ ≫ T.map s' ≫ T.map xs) ⊗≫
          (G.map (X.map cY ≫ cX) ≫ g₁) ◁ (T.mapComp s' xs).inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ (t₁ ≫ X.map τ) ◁ (X.mapComp yg cY').inv ▷ x₂ ⊗≫ t₁ ◁ S ▷ x₂ ⊗≫
          t₁ ◁ ((X.mapComp (G.map cY) g₀).hom ▷ (X.map (T.map s) ≫ x₂) ≫
            (X.map (G.map cY) ≫ X.map g₀) ◁ κ.hom) ⊗≫ ν.inv ▷ (X.map g₀ ≫ x₁ ≫ T.map xs) ⊗≫
          G.map (X.map cY) ◁ pX.hom ▷ T.map xs ⊗≫
          (G.mapComp (X.map cY) cX).inv ▷ (g₁ ≫ T.map s' ≫ T.map xs) ⊗≫
          (G.map (X.map cY ≫ cX) ≫ g₁) ◁ (T.mapComp s' xs).inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

variable {c : X.obj yt ⟶ T.obj d₂} {v : G.obj (X.obj yt) ⟶ X.obj y'} {c' : X.obj y'' ⟶ T.obj d₃}
  {w : e₂ ⟶ d₃}

/-- **A square with its sides exchanged is pasted if the square is.** -/
theorem legsComm_pasteTurned {pY : τ ≫ yg ≫ cY' ≅ (G.map cY ≫ g₀) ≫ T.map s}
    {pX : t₂ ≫ X.map g₀ ≫ x₁ ≅ (G.map cX ≫ g₁) ≫ T.map s'}
    {ν : G.map (X.map cY) ≫ t₂ ≅ t₁ ≫ X.map (G.map cY)} {κ : X.map (T.map s) ≫ x₂ ≅ x₁ ≫ T.map xs}
    {p : v ≫ X.map yg ≫ c' ≅ (G.map c ≫ g₁) ≫ T.map w} (σ : c ≅ X.map cY ≫ cX)
    (σ' : c' ≅ X.map cY' ≫ x₂) (r' : v ≅ t₁ ≫ X.map τ) (r : w ≅ s' ≫ xs)
    (h : ReadsOver T p r' r (whiskerRightIso (G.map₂Iso σ) g₁)
      (whiskerLeftIso (X.map yg) σ' ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (X.mapComp yg cY').symm x₂) (pasteUnturned pY pX ν κ)) :
    LegsComm (Bicategory.conjSquare (invertSquare p) (whiskerRightIso r' (X.map yg)) (Iso.refl _))
      (Bicategory.conjSquare (pasteTurned pY pX ν κ) (Iso.refl _)
        (whiskerLeftIso g₁ (T.map₂Iso r)).symm) (G.map₂ σ.hom) σ'.hom := by
  rw [legsComm_iff_inv]
  simp only [ReadsOver, Reads, readComp, Bicategory.conjSquare, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_inv, Iso.refl_symm, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_inv,
    core_pasteTurned_inv, Category.assoc] at h ⊢
  have h' : p.hom ≫ G.map₂ σ.hom ▷ g₁ ▷ T.map w = (r'.hom ▷ (X.map yg ≫ c') ≫ (t₁ ≫ X.map τ) ◁
      (X.map yg ◁ σ'.hom ≫ (α_ (X.map yg) (X.map cY') x₂).inv ≫ (X.mapComp yg cY').inv ▷ x₂) ≫
        (pasteUnturned pY pX ν κ).hom) ≫ (G.map (X.map cY ≫ cX) ≫ g₁) ◁ T.map₂ r.inv := by
    rw [← h, Category.assoc, Category.assoc, ← Bicategory.whiskerLeft_comp, ← T.map₂_comp,
      Iso.hom_inv_id, T.map₂_id, Bicategory.whiskerLeft_id, Category.comp_id]
  calc
    _ = 𝟙 _ ⊗≫ r'.inv ▷ (X.map yg ≫ c') ⊗≫ (p.hom ≫ G.map₂ σ.hom ▷ g₁ ▷ T.map w) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (r'.inv ≫ r'.hom) ▷ (X.map yg ≫ c') ⊗≫ (t₁ ≫ X.map τ) ◁ (X.map yg ◁ σ'.hom ≫
          (α_ (X.map yg) (X.map cY') x₂).inv ≫ (X.mapComp yg cY').inv ▷ x₂) ⊗≫
          (pasteUnturned pY pX ν κ).hom ⊗≫
          (G.map (X.map cY ≫ cX) ≫ g₁) ◁ T.map₂ r.inv ⊗≫ 𝟙 _ := by
      rw [h']
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      bicategory

end FurtherProofs.EmergentFermions

end
