/-
Pasting squares with split ends.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassNatural

/-!
# Squares of composites

When a square is pasted from two squares, and its ends are split along those of the two, it is
pasted in the same way after the squares are inverted.

* `FurtherProofs.EmergentFermions.invertSquare_splitComposite`: the square of a composite.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open CategoryTheory.Bicategory (pasteNat)

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {E : Type u₂} [Bicategory.{w₂, v₂} E]

/-- Two squares, one after the other or both at once. -/
theorem core_passPaste {x₀ x₁ x₂ x' y₀ y' o o₁ o₂ p q q' : E}
    {T : o ⟶ p} {c₁ : p ⟶ q} {c₂ : q ⟶ q'} {d₁ : q' ⟶ x'} {b : x' ⟶ y'} {e₁ : q ⟶ x₁}
    {g : x₁ ⟶ x'} (ν₁ : c₂ ≫ d₁ ≅ e₁ ≫ g) {w : p ⟶ x₁} (z₁ : w ≅ c₁ ≫ e₁)
    {f : x₁ ⟶ y'} (j₁ : f ≅ g ≫ b) {w' : o ⟶ x₀} {t : x₀ ⟶ x₁} (B₁ : T ≫ w ≅ w' ≫ t)
    {f' : x₀ ⟶ y₀} {t' : y₀ ⟶ y'} (B₂ : t ≫ f ≅ f' ≫ t') {c' : o ⟶ o₁} {e' : o₁ ⟶ x₀}
    (z₂ : w' ≅ c' ≫ e') {g' : x₀ ⟶ x₂} {b' : x₂ ⟶ y₀} (j₂ : f' ≅ g' ≫ b') {k : o₁ ⟶ o₂}
    {g₁ : o₂ ⟶ x₂} (ν₂ : k ≫ g₁ ≅ e' ≫ g') {cc : p ⟶ q'} (κ₁ : cc ≅ c₁ ≫ c₂)
    {l : o ⟶ o₂} (κ₂ : l ≅ c' ≫ k) {tg : x₀ ⟶ x'} (m : tg ≅ t ≫ g) {bt : x₂ ⟶ y'}
    (m' : bt ≅ b' ≫ t') :
    𝟙 _ ⊗≫ T ◁ (κ₁.inv ≫ κ₁.hom) ▷ (d₁ ≫ b) ⊗≫ T ◁ c₁ ◁ ν₁.hom ▷ b ⊗≫
        T ◁ ((c₁ ≫ e₁) ◁ j₁.inv ≫ z₁.inv ▷ f) ⊗≫ B₁.hom ▷ f ⊗≫ w' ◁ B₂.hom ⊗≫
        (z₂.hom ▷ f' ≫ (c' ≫ e') ◁ j₂.hom) ▷ t' ⊗≫ c' ◁ ν₂.inv ▷ (b' ≫ t') ⊗≫
        (κ₂.inv ▷ (g₁ ≫ b' ≫ t') ≫ l ◁ g₁ ◁ m'.inv) =
      𝟙 (((T ≫ c₁) ≫ c₂) ≫ d₁ ≫ b) ⊗≫ T ◁ c₁ ◁ ν₁.hom ▷ b ⊗≫ T ◁ z₁.inv ▷ (g ≫ b) ⊗≫
        B₁.hom ▷ (g ≫ b) ⊗≫ z₂.hom ▷ (t ≫ g ≫ b) ⊗≫ c' ◁ e' ◁ (m.inv ≫ m.hom) ▷ b ⊗≫
        c' ◁ e' ◁ (t ◁ j₁.inv ≫ B₂.hom ≫ j₂.hom ▷ t') ⊗≫ c' ◁ e' ◁ g' ◁ m'.inv ⊗≫
        c' ◁ ν₂.inv ▷ bt ⊗≫ κ₂.inv ▷ (g₁ ≫ bt) := by
  rw [Iso.inv_hom_id, Iso.inv_hom_id]
  calc
    _ = 𝟙 _ ⊗≫ T ◁ c₁ ◁ ν₁.hom ▷ b ⊗≫ T ◁ z₁.inv ▷ (g ≫ b) ⊗≫
          ((T ≫ w) ◁ j₁.inv ≫ B₁.hom ▷ f) ⊗≫ w' ◁ B₂.hom ⊗≫
          (z₂.hom ▷ f' ≫ (c' ≫ e') ◁ j₂.hom) ▷ t' ⊗≫ c' ◁ ν₂.inv ▷ (b' ≫ t') ⊗≫
          (κ₂.inv ▷ (g₁ ≫ b' ≫ t') ≫ l ◁ g₁ ◁ m'.inv) := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ T ◁ c₁ ◁ ν₁.hom ▷ b ⊗≫ T ◁ z₁.inv ▷ (g ≫ b) ⊗≫ B₁.hom ▷ (g ≫ b) ⊗≫
          (w' ◁ (t ◁ j₁.inv ≫ B₂.hom) ≫ z₂.hom ▷ (f' ≫ t')) ⊗≫
          (c' ≫ e') ◁ j₂.hom ▷ t' ⊗≫ c' ◁ ν₂.inv ▷ (b' ≫ t') ⊗≫
          (κ₂.inv ▷ (g₁ ≫ b' ≫ t') ≫ l ◁ g₁ ◁ m'.inv) := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ T ◁ c₁ ◁ ν₁.hom ▷ b ⊗≫ T ◁ z₁.inv ▷ (g ≫ b) ⊗≫ B₁.hom ▷ (g ≫ b) ⊗≫
          z₂.hom ▷ (t ≫ g ≫ b) ⊗≫ c' ◁ e' ◁ (t ◁ j₁.inv ≫ B₂.hom ≫ j₂.hom ▷ t') ⊗≫
          c' ◁ (ν₂.inv ▷ (b' ≫ t') ≫ (k ≫ g₁) ◁ m'.inv) ⊗≫ κ₂.inv ▷ (g₁ ≫ bt) := by
      rw [whisker_exchange, ← whisker_exchange κ₂.inv]; bicategory
    _ = _ := by
      rw [← whisker_exchange]; bicategory

variable {D : Type u₁} [Bicategory.{w₁, v₁} D]

/-- The image of a square with split ends. -/
theorem core_mapSplitEnds (F : D ⥤ᵖ E) {r₀ r₁ r₂ r' s₀ s' : D} {β : r' ⟶ s'} {γ : r₁ ⟶ r'}
    {ψ : r₁ ⟶ s'} (y₁ : ψ ≅ γ ≫ β) {τ : r₀ ⟶ r₁} {ψ' : r₀ ⟶ s₀} {τ' : s₀ ⟶ s'}
    (B : τ ≫ ψ ≅ ψ' ≫ τ') {γ' : r₀ ⟶ r₂} {β' : r₂ ⟶ s₀} (y₂ : ψ' ≅ γ' ≫ β') :
    (F.mapSquare (invertSquare (Bicategory.conjSquare B y₂ y₁)).symm).hom =
      (F.mapComp τ γ).hom ▷ F.map β ≫ (α_ _ _ _).hom ≫
        F.map τ ◁ ((F.mapComp γ β).inv ≫ F.map₂ y₁.inv) ≫ (F.mapSquare B).hom ≫
        (F.map₂ y₂.hom ≫ (F.mapComp γ' β').hom) ▷ F.map τ' ≫ (α_ _ _ _).hom ≫
          F.map γ' ◁ (F.mapComp β' τ').inv := by
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    Iso.trans_inv, Bicategory.conjSquare,
    PrelaxFunctor.map₂Iso_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂_comp,
    F.map₂_associator, F.map₂_whisker_left, F.map₂_whisker_right, Category.assoc]
  simp

/-- A square of a composite is pasted from those of the factors. -/
theorem core_passComposite (F : D ⥤ᵖ E) {r₀ r₁ r₂ r' s₀ s' : D} {o o₁ o₂ p q q' : E}
    {T : o ⟶ p} {c₁ : p ⟶ q} {c₂ : q ⟶ q'} {d₁ : q' ⟶ F.obj r'} {β : r' ⟶ s'} {e₁ : q ⟶ F.obj r₁}
    {γ : r₁ ⟶ r'} (ν₁ : c₂ ≫ d₁ ≅ e₁ ≫ F.map γ) {w : p ⟶ F.obj r₁} (z₁ : w ≅ c₁ ≫ e₁)
    {ψ : r₁ ⟶ s'} (y₁ : ψ ≅ γ ≫ β) {w' : o ⟶ F.obj r₀} {τ : r₀ ⟶ r₁} (B₁ : T ≫ w ≅ w' ≫ F.map τ)
    {ψ' : r₀ ⟶ s₀} {τ' : s₀ ⟶ s'} (B₂ : τ ≫ ψ ≅ ψ' ≫ τ') {c' : o ⟶ o₁} {e' : o₁ ⟶ F.obj r₀}
    (z₂ : w' ≅ c' ≫ e') {γ' : r₀ ⟶ r₂} {β' : r₂ ⟶ s₀} (y₂ : ψ' ≅ γ' ≫ β') {k : o₁ ⟶ o₂}
    {g₁ : o₂ ⟶ F.obj r₂} (ν₂ : k ≫ g₁ ≅ e' ≫ F.map γ') {cc : p ⟶ q'} (κ₁ : cc ≅ c₁ ≫ c₂)
    {l : o ⟶ o₂} (κ₂ : l ≅ c' ≫ k) :
    whiskerRightIso (whiskerLeftIso T κ₁ ≪≫ (α_ T c₁ c₂).symm).symm (d₁ ≫ F.map β) ≪≫
        (invertSquare (Bicategory.conjSquare (pasteNat B₁ (F.mapSquare B₂))
          (splitComposite y₂ z₂ ν₂ κ₂.symm) (splitComposite y₁ z₁ ν₁ κ₁.symm))).symm ≪≫
        whiskerLeftIso l (whiskerLeftIso g₁ (F.mapComp β' τ') ≪≫ (α_ _ _ _).symm).symm =
      (α_ _ _ _).symm ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso (T ≫ c₁) ν₁ ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (invertSquare (Bicategory.conjSquare B₁ z₂ z₁)).symm (F.map γ) ≪≫
            α_ _ _ _) (F.map β) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso c' (whiskerRightIso
          (whiskerLeftIso e' (F.mapComp τ γ) ≪≫ (α_ _ _ _).symm).symm (F.map β) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso e' (F.mapSquare (invertSquare (Bicategory.conjSquare B₂ y₂ y₁)).symm) ≪≫
            (α_ _ _ _).symm ≪≫ whiskerRightIso ν₂.symm _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso κ₂.symm _ := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, core_mapSplitEnds]
  simp only [splitComposite, Bicategory.conjSquare, pasteNat, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, F.map₂Iso_hom, F.map₂Iso_inv]
  have h := core_passPaste ν₁ z₁ (F.map₂Iso y₁ ≪≫ F.mapComp γ β) B₁ (F.mapSquare B₂) z₂
    (F.map₂Iso y₂ ≪≫ F.mapComp γ' β') ν₂ κ₁ κ₂ (F.mapComp τ γ) (F.mapComp β' τ')
  simp only [Iso.trans_hom, Iso.trans_inv, F.map₂Iso_hom, F.map₂Iso_inv] at h
  refine Eq.trans ?_ (h.trans ?_)
  · bicategory
  · bicategory

/-- **The square of a composite is pasted from those of the factors**, after the sides are
exchanged. -/
theorem invertSquare_splitComposite (F : D ⥤ᵖ E) {r₀ r₁ r₂ r' s₀ s' : D} {o o₁ o₂ p q q' : E}
    {T : o ⟶ p} {c₁ : p ⟶ q} {c₂ : q ⟶ q'} {d₁ : q' ⟶ F.obj r'} {β : r' ⟶ s'} {e₁ : q ⟶ F.obj r₁}
    {γ : r₁ ⟶ r'} (ν₁ : c₂ ≫ d₁ ≅ e₁ ≫ F.map γ) {w : p ⟶ F.obj r₁} (z₁ : w ≅ c₁ ≫ e₁)
    {ψ : r₁ ⟶ s'} (y₁ : ψ ≅ γ ≫ β) {w' : o ⟶ F.obj r₀} {τ : r₀ ⟶ r₁} (B₁ : T ≫ w ≅ w' ≫ F.map τ)
    {ψ' : r₀ ⟶ s₀} {τ' : s₀ ⟶ s'} (B₂ : τ ≫ ψ ≅ ψ' ≫ τ') {c' : o ⟶ o₁} {e' : o₁ ⟶ F.obj r₀}
    (z₂ : w' ≅ c' ≫ e') {γ' : r₀ ⟶ r₂} {β' : r₂ ⟶ s₀} (y₂ : ψ' ≅ γ' ≫ β') {k : o₁ ⟶ o₂}
    {g₁ : o₂ ⟶ F.obj r₂} (ν₂ : k ≫ g₁ ≅ e' ≫ F.map γ') {cc : p ⟶ q'} (κ₁ : cc ≅ c₁ ≫ c₂)
    {l : o ⟶ o₂} (κ₂ : l ≅ c' ≫ k) :
    whiskerLeftIso l (whiskerLeftIso g₁ (F.mapComp β' τ') ≪≫ (α_ _ _ _).symm) ≪≫
        invertSquare (Bicategory.conjSquare (pasteNat B₁ (F.mapSquare B₂))
          (splitComposite y₂ z₂ ν₂ κ₂.symm) (splitComposite y₁ z₁ ν₁ κ₁.symm)) ≪≫
        whiskerRightIso (whiskerLeftIso T κ₁ ≪≫ (α_ T c₁ c₂).symm) (d₁ ≫ F.map β) =
      whiskerRightIso κ₂ _ ≪≫ sqVPaste
        (pasteNat (invertSquare (Bicategory.conjSquare B₁ z₂ z₁)) ν₁.symm)
        (pasteNat ν₂ (F.mapSquare (invertSquare (Bicategory.conjSquare B₂ y₂ y₁))) ≪≫
          whiskerRightIso (whiskerLeftIso e' (F.mapComp τ γ) ≪≫ (α_ _ _ _).symm) (F.map β)) := by
  have h := congrArg Iso.inv (core_passComposite F ν₁ z₁ y₁ B₁ B₂ z₂ y₂ ν₂ κ₁ κ₂)
  rw [Pseudofunctor.mapSquare_symm] at h
  generalize F.mapSquare (invertSquare (Bicategory.conjSquare B₂ y₂ y₁)) = P₂ at h ⊢
  generalize invertSquare (Bicategory.conjSquare B₁ z₂ z₁) = P₁ at h ⊢
  generalize invertSquare (Bicategory.conjSquare (pasteNat B₁ (F.mapSquare B₂))
    (splitComposite y₂ z₂ ν₂ κ₂.symm) (splitComposite y₁ z₁ ν₁ κ₁.symm)) = P₀ at h ⊢
  ext
  simp only [sqVPaste, pasteNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Category.assoc] at h ⊢
  refine h.trans ?_
  bicategory

end FurtherProofs.EmergentFermions

end
