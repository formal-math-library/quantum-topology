/-
The square of a braiding with a composite half-braiding, over plain cells.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.BraidingMonoidalCore

/-!
# Passing a composite, over plain cells

A half-braiding passes a composite of two half-braidings at once, or one factor after the other. At
an object both are pasted from the same cells, by the cocycle law of the half-braiding and by the
naturality of its splittings.

* `FurtherProofs.EmergentFermions.core_braidComposite`: the two pastings agree.
* `FurtherProofs.EmergentFermions.core_readsBraidComposite`: the same as a relation of squares.
-/

universe w₁ v₁ u₁

open CategoryTheory Bicategory FarTopology.Fusion

namespace FurtherProofs.EmergentFermions

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q]

/-- **Passing a composite**, over plain cells. -/
theorem core_braidComposite {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ o₁₀ o₁₁ : Q} {β : o₀ ⟶ o₁} {γ : o₁ ⟶ o₂}
    {η : o₂ ⟶ o₃} {l : o₃ ⟶ o₄} {g : o₄ ⟶ o₅} {al : o₀ ⟶ o₆} {ag : o₆ ⟶ o₇} {η₀ : o₇ ⟶ o₈}
    {ψ : o₈ ⟶ o₉} {φ : o₉ ⟶ o₅} {β₂ : o₆ ⟶ o₁₀} {bl : o₁ ⟶ o₁₀} {η₂ : o₁₀ ⟶ o₁₁} {φ₂ : o₁₁ ⟶ o₄}
    {g₂ : o₁₁ ⟶ o₉} {κ₀ : o₁ ⟶ o₃} {κ₁ : o₁₀ ⟶ o₄} {κ₂ : o₆ ⟶ o₁₁} {κ₃ : o₇ ⟶ o₉} {χ : o₀ ⟶ o₂}
    {χ₂ : o₈ ⟶ o₅} {H₁ H₂ : o₀ ⟶ o₃} {H₃ H₄ : o₆ ⟶ o₄} {H₅ H₆ : o₇ ⟶ o₅} (t : χ ≅ β ≫ γ)
    (t' : χ₂ ≅ ψ ≫ φ) (t₀ : κ₀ ≅ γ ≫ η) (t₁ : κ₁ ≅ η₂ ≫ φ₂) (t₂ : κ₂ ≅ β₂ ≫ η₂) (t₃ : κ₃ ≅ η₀ ≫ ψ)
    (s₁ : H₁ ≅ χ ≫ η) (s₂ : H₂ ≅ β ≫ κ₀) (s₃ : H₃ ≅ β₂ ≫ κ₁) (s₄ : H₄ ≅ κ₂ ≫ φ₂)
    (s₅ : H₅ ≅ κ₃ ≫ φ) (s₆ : H₆ ≅ η₀ ≫ χ₂) (r₁ : H₂ ≅ H₁) (r₂ : H₃ ≅ H₄) (r₃ : H₆ ≅ H₅)
    (ν₁ : al ≫ β₂ ≅ β ≫ bl) (ν₂ : φ₂ ≫ g ≅ g₂ ≫ φ) (Nl : bl ≫ κ₁ ≅ κ₀ ≫ l) (Ng : ag ≫ κ₃ ≅ κ₂ ≫ g₂)
    (L : al ≫ H₃ ≅ H₂ ≫ l) (R : ag ≫ H₅ ≅ H₄ ≫ g)
    (F₁ : r₁.hom ≫ s₁.hom ≫ t.hom ▷ η = s₂.hom ≫ β ◁ t₀.hom ≫ (α_ β γ η).inv)
    (F₂ : r₂.hom ≫ s₄.hom ≫ t₂.hom ▷ φ₂ = s₃.hom ≫ β₂ ◁ t₁.hom ≫ (α_ β₂ η₂ φ₂).inv)
    (F₃ : r₃.hom ≫ s₅.hom ≫ t₃.hom ▷ φ = s₆.hom ≫ η₀ ◁ t'.hom ≫ (α_ η₀ ψ φ).inv)
    (F₄ : SquareComm L (pasteNat ν₁ Nl) s₂.hom s₃.hom)
    (F₅ : SquareComm R (pasteNat Ng ν₂.symm) s₄.hom s₅.hom) :
    𝟙 _ ⊗≫ t.inv ▷ (η ≫ l ≫ g) ⊗≫ s₁.inv ▷ (l ≫ g) ⊗≫ r₁.inv ▷ (l ≫ g) ⊗≫ L.inv ▷ g ⊗≫
        al ◁ r₂.hom ▷ g ⊗≫ al ◁ R.inv ⊗≫ al ◁ ag ◁ r₃.inv ⊗≫ al ◁ ag ◁ s₆.hom ⊗≫
        al ◁ ag ◁ η₀ ◁ t'.hom ⊗≫ 𝟙 (al ≫ ag ≫ η₀ ≫ ψ ≫ φ) =
      𝟙 (β ≫ γ ≫ η ≫ l ≫ g) ⊗≫ β ◁ t₀.inv ▷ (l ≫ g) ⊗≫ β ◁ Nl.inv ▷ g ⊗≫ β ◁ bl ◁ t₁.hom ▷ g ⊗≫
        β ◁ bl ◁ η₂ ◁ ν₂.hom ⊗≫ ν₁.inv ▷ (η₂ ≫ g₂ ≫ φ) ⊗≫ al ◁ t₂.inv ▷ (g₂ ≫ φ) ⊗≫
        al ◁ Ng.inv ▷ φ ⊗≫ al ◁ ag ◁ t₃.hom ▷ φ ⊗≫ 𝟙 _ := by
  have F₁' : t.inv ▷ η ≫ s₁.inv ≫ r₁.inv ≫ s₂.hom = (α_ β γ η).hom ≫ β ◁ t₀.inv := by
    have h : s₂.hom = r₁.hom ≫ s₁.hom ≫ t.hom ▷ η ≫ (α_ β γ η).hom ≫ β ◁ t₀.inv := by
      rw [reassoc_of% F₁]
      simp
    rw [h]
    simp
  have F₂' : s₃.inv ≫ r₂.hom ≫ s₄.hom = β₂ ◁ t₁.hom ≫ (α_ β₂ η₂ φ₂).inv ≫ t₂.inv ▷ φ₂ := by
    rw [Iso.inv_comp_eq, ← cancel_mono (t₂.hom ▷ φ₂)]
    simpa using F₂
  have F₃' : s₅.inv ≫ r₃.inv ≫ s₆.hom ≫ η₀ ◁ t'.hom = t₃.hom ▷ φ ≫ (α_ η₀ ψ φ).hom := by
    rw [Iso.inv_comp_eq, Iso.inv_comp_eq, reassoc_of% F₃]
    simp
  have F₄' : L.inv = s₂.hom ▷ l ≫ (α_ β κ₀ l).hom ≫ β ◁ Nl.inv ≫ (α_ β bl κ₁).inv ≫ ν₁.inv ▷ κ₁ ≫
      (α_ al β₂ κ₁).hom ≫ al ◁ s₃.inv := by
    rw [← cancel_epi L.hom, Iso.hom_inv_id, ← reassoc_of% F₄]
    simp [pasteNat]
  have F₅' : R.inv = s₄.hom ▷ g ≫ (α_ κ₂ φ₂ g).hom ≫ κ₂ ◁ ν₂.hom ≫ (α_ κ₂ g₂ φ).inv ≫ Ng.inv ▷ φ ≫
      (α_ ag κ₃ φ).hom ≫ ag ◁ s₅.inv := by
    rw [← cancel_epi R.hom, Iso.hom_inv_id, ← reassoc_of% F₅]
    simp [pasteNat]
  calc
    _ = 𝟙 _ ⊗≫ (t.inv ▷ η ≫ s₁.inv ≫ r₁.inv ≫ s₂.hom) ▷ (l ≫ g) ⊗≫ β ◁ Nl.inv ▷ g ⊗≫
          ν₁.inv ▷ (κ₁ ≫ g) ⊗≫ al ◁ (s₃.inv ≫ r₂.hom ≫ s₄.hom) ▷ g ⊗≫ al ◁ κ₂ ◁ ν₂.hom ⊗≫
          al ◁ Ng.inv ▷ φ ⊗≫ al ◁ ag ◁ (s₅.inv ≫ r₃.inv ≫ s₆.hom ≫ η₀ ◁ t'.hom) ⊗≫ 𝟙 _ := by
      rw [F₄', F₅']; bicategory
    _ = 𝟙 _ ⊗≫ β ◁ t₀.inv ▷ (l ≫ g) ⊗≫ β ◁ Nl.inv ▷ g ⊗≫
          (ν₁.inv ▷ (κ₁ ≫ g) ≫ (al ≫ β₂) ◁ t₁.hom ▷ g) ⊗≫
          al ◁ (t₂.inv ▷ (φ₂ ≫ g) ≫ κ₂ ◁ ν₂.hom) ⊗≫
          al ◁ Ng.inv ▷ φ ⊗≫ al ◁ ag ◁ t₃.hom ▷ φ ⊗≫ 𝟙 _ := by
      rw [F₁', F₂', F₃']; bicategory
    _ = 𝟙 _ ⊗≫ β ◁ t₀.inv ▷ (l ≫ g) ⊗≫ β ◁ Nl.inv ▷ g ⊗≫ β ◁ bl ◁ t₁.hom ▷ g ⊗≫
          (ν₁.inv ▷ (η₂ ≫ φ₂ ≫ g) ≫ (al ≫ β₂) ◁ η₂ ◁ ν₂.hom) ⊗≫ al ◁ t₂.inv ▷ (g₂ ≫ φ) ⊗≫
          al ◁ Ng.inv ▷ φ ⊗≫ al ◁ ag ◁ t₃.hom ▷ φ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- 2-cells between the legs of the naturality square, in the square of a braiding. -/
theorem core_squareComm_braidIso_legs {o o₁ o₂ o₃ o₄ o₅ : Q} {β : o ⟶ o₁} {p : o₁ ⟶ o₂}
    {u u' : o₂ ⟶ o₃} {c c' : o ⟶ o₄} {r : o₄ ⟶ o₅} {β' : o₅ ⟶ o₃} {H : o ⟶ o₂} {H' : o₄ ⟶ o₃}
    (s : H ≅ β ≫ p) (s' : H' ≅ r ≫ β') {N : c ≫ H' ≅ H ≫ u} {N' : c' ≫ H' ≅ H ≫ u'} {v : c ⟶ c'}
    {w : u ⟶ u'} (h : LegsComm N N' v w) :
    SquareComm (braidIso s s' N) (braidIso s s' N') (v ▷ r) (p ◁ w) := by
  have h' : H ◁ w ≫ N'.inv = N.inv ≫ v ▷ H' := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  simp only [SquareComm, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ ((β ≫ p) ◁ w ≫ s.inv ▷ u') ⊗≫ N'.inv ⊗≫ c' ◁ s'.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ s.inv ▷ u ⊗≫ (H ◁ w ≫ N'.inv) ⊗≫ c' ◁ s'.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ s.inv ▷ u ⊗≫ N.inv ⊗≫ (v ▷ H' ≫ c' ◁ s'.hom) ⊗≫ 𝟙 _ := by
      rw [h']; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- **Passing a composite**, as a relation of squares. -/
theorem core_readsBraidComposite {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ o₁₀ o₁₁ : Q} {β : o₀ ⟶ o₁}
    {γ : o₁ ⟶ o₂} {η : o₂ ⟶ o₃} {l : o₃ ⟶ o₄} {g : o₄ ⟶ o₅} {al : o₀ ⟶ o₆} {ag : o₆ ⟶ o₇}
    {η₀ : o₇ ⟶ o₈} {ψ : o₈ ⟶ o₉} {φ : o₉ ⟶ o₅} {β₂ : o₆ ⟶ o₁₀} {bl : o₁ ⟶ o₁₀} {η₂ : o₁₀ ⟶ o₁₁}
    {φ₂ : o₁₁ ⟶ o₄} {g₂ : o₁₁ ⟶ o₉} {κ₀ : o₁ ⟶ o₃} {κ₁ : o₁₀ ⟶ o₄} {κ₂ : o₆ ⟶ o₁₁} {κ₃ : o₇ ⟶ o₉}
    {χ : o₀ ⟶ o₂} {χ₂ Φ : o₈ ⟶ o₅} {H₁ H₂ : o₀ ⟶ o₃} {H₃ H₄ : o₆ ⟶ o₄} {H₅ H₆ : o₇ ⟶ o₅}
    {W₁ : o₀ ⟶ o₇} {W₂ : o₂ ⟶ o₄} {W₃ : o₁ ⟶ o₁₁} (w₁ : W₁ ≅ al ≫ ag) (w₂ : W₂ ≅ η ≫ l)
    (w₃ : W₃ ≅ bl ≫ η₂) (t : χ ≅ β ≫ γ) (t' : χ₂ ≅ Φ) (τ : Φ ≅ ψ ≫ φ) (t₀ : κ₀ ≅ γ ≫ η)
    (t₁ : κ₁ ≅ η₂ ≫ φ₂) (t₂ : κ₂ ≅ β₂ ≫ η₂) (t₃ : κ₃ ≅ η₀ ≫ ψ) (s₁ : H₁ ≅ χ ≫ η) (s₂ : H₂ ≅ β ≫ κ₀)
    (s₃ : H₃ ≅ β₂ ≫ κ₁) (s₄ : H₄ ≅ κ₂ ≫ φ₂) (s₅ : H₅ ≅ κ₃ ≫ φ) (s₆ : H₆ ≅ η₀ ≫ χ₂) (r₁ : H₂ ≅ H₁)
    (r₂ : H₃ ≅ H₄) (r₃ : H₆ ≅ H₅) (ν₁ : al ≫ β₂ ≅ β ≫ bl) (ν₂ : φ₂ ≫ g ≅ g₂ ≫ φ)
    (Nl : bl ≫ κ₁ ≅ κ₀ ≫ l) (Ng : ag ≫ κ₃ ≅ κ₂ ≫ g₂) (L : al ≫ H₃ ≅ H₂ ≫ l) (R : ag ≫ H₅ ≅ H₄ ≫ g)
    (m : γ ≫ W₂ ≅ W₃ ≫ φ₂) (hm : SquareComm m (braidIso t₀ t₁ Nl) w₃.hom w₂.hom)
    (F₁ : r₁.hom ≫ s₁.hom ≫ t.hom ▷ η = s₂.hom ≫ β ◁ t₀.hom ≫ (α_ β γ η).inv)
    (F₂ : r₂.hom ≫ s₄.hom ≫ t₂.hom ▷ φ₂ = s₃.hom ≫ β₂ ◁ t₁.hom ≫ (α_ β₂ η₂ φ₂).inv)
    (F₃ : r₃.hom ≫ s₅.hom ≫ t₃.hom ▷ φ = s₆.hom ≫ η₀ ◁ (t'.hom ≫ τ.hom) ≫ (α_ η₀ ψ φ).inv)
    (F₄ : SquareComm L (pasteNat ν₁ Nl) s₂.hom s₃.hom)
    (F₅ : SquareComm R (pasteNat Ng ν₂.symm) s₄.hom s₅.hom) :
    χ ◁ (w₂.hom ▷ g ≫ (α_ _ _ _).hom) ≫
        (braidIso s₁ s₆ (Bicategory.conjSquare (whiskerRightIso w₁ H₆ ≪≫ Bicategory.sqVPaste L
          (Bicategory.conjSquare R r₂.symm r₃.symm)) r₁ (Iso.refl _))).hom ≫
        (W₁ ≫ η₀) ◁ t'.hom =
      t.hom ▷ (W₂ ≫ g) ≫ (Bicategory.sqVPaste
        (Bicategory.conjSquare (pasteNat ν₁.symm (braidIso t₂ t₃ Ng))
          ((α_ _ _ _).symm ≪≫ whiskerRightIso w₁.symm η₀)
          ((α_ _ _ _).symm ≪≫ whiskerRightIso w₃.symm g₂)) (pasteNat m ν₂)).hom ≫
        (W₁ ≫ η₀) ◁ τ.inv := by
  have key := core_braidComposite t (t' ≪≫ τ) t₀ t₁ t₂ t₃ s₁ s₂ s₃ s₄ s₅ s₆ r₁ r₂ r₃ ν₁ ν₂ Nl Ng
    L R F₁ F₂ F₃ F₄ F₅
  have hm' : m.hom = γ ◁ w₂.hom ≫ (braidIso t₀ t₁ Nl).hom ≫ w₃.inv ▷ φ₂ := by
    rw [reassoc_of% hm, hom_inv_whiskerRight, Category.comp_id]
  simp only [Bicategory.sqVPaste, Bicategory.conjSquare, pasteNat, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_inv, hm', Iso.refl_hom] at key ⊢
  calc
    _ = 𝟙 _ ⊗≫ χ ◁ w₂.hom ▷ g ⊗≫ (t.hom ≫ t.inv) ▷ (η ≫ l ≫ g) ⊗≫ s₁.inv ▷ (l ≫ g) ⊗≫
          r₁.inv ▷ (l ≫ g) ⊗≫ L.inv ▷ g ⊗≫ al ◁ r₂.hom ▷ g ⊗≫ al ◁ R.inv ⊗≫
          al ◁ ag ◁ r₃.inv ⊗≫ (w₁.inv ▷ H₆ ≫ W₁ ◁ s₆.hom) ⊗≫
          W₁ ◁ η₀ ◁ (t'.hom ≫ τ.hom ≫ τ.inv) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, Iso.hom_inv_id]
      bicategory
    _ = 𝟙 _ ⊗≫ (χ ◁ w₂.hom ▷ g ≫ t.hom ▷ ((η ≫ l) ≫ g)) ⊗≫ t.inv ▷ (η ≫ l ≫ g) ⊗≫
          s₁.inv ▷ (l ≫ g) ⊗≫ r₁.inv ▷ (l ≫ g) ⊗≫ L.inv ▷ g ⊗≫ al ◁ r₂.hom ▷ g ⊗≫
          al ◁ R.inv ⊗≫ al ◁ ag ◁ r₃.inv ⊗≫ al ◁ ag ◁ s₆.hom ⊗≫
          (w₁.inv ▷ (η₀ ≫ χ₂) ≫ W₁ ◁ η₀ ◁ (t'.hom ≫ τ.hom)) ⊗≫ W₁ ◁ η₀ ◁ τ.inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange w₁.inv s₆.hom]
      bicategory
    _ = 𝟙 _ ⊗≫ t.hom ▷ (W₂ ≫ g) ⊗≫ (β ≫ γ) ◁ w₂.hom ▷ g ⊗≫
          (𝟙 (β ≫ γ ≫ η ≫ l ≫ g) ⊗≫ t.inv ▷ (η ≫ l ≫ g) ⊗≫ s₁.inv ▷ (l ≫ g) ⊗≫
            r₁.inv ▷ (l ≫ g) ⊗≫ L.inv ▷ g ⊗≫ al ◁ r₂.hom ▷ g ⊗≫ al ◁ R.inv ⊗≫
            al ◁ ag ◁ r₃.inv ⊗≫ al ◁ ag ◁ s₆.hom ⊗≫ al ◁ ag ◁ η₀ ◁ (t'.hom ≫ τ.hom) ⊗≫
            𝟙 (al ≫ ag ≫ η₀ ≫ ψ ≫ φ)) ⊗≫ w₁.inv ▷ (η₀ ≫ ψ ≫ φ) ⊗≫ W₁ ◁ η₀ ◁ τ.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange t.hom, ← whisker_exchange w₁.inv]
      bicategory
    _ = 𝟙 _ ⊗≫ t.hom ▷ (W₂ ≫ g) ⊗≫ (β ≫ γ) ◁ w₂.hom ▷ g ⊗≫ β ◁ t₀.inv ▷ (l ≫ g) ⊗≫
          β ◁ Nl.inv ▷ g ⊗≫ β ◁ bl ◁ t₁.hom ▷ g ⊗≫ β ◁ (w₃.inv ≫ w₃.hom) ▷ (φ₂ ≫ g) ⊗≫
          β ◁ bl ◁ η₂ ◁ ν₂.hom ⊗≫ ν₁.inv ▷ (η₂ ≫ g₂ ≫ φ) ⊗≫ al ◁ t₂.inv ▷ (g₂ ≫ φ) ⊗≫
          al ◁ Ng.inv ▷ φ ⊗≫ al ◁ ag ◁ t₃.hom ▷ φ ⊗≫ w₁.inv ▷ (η₀ ≫ ψ ≫ φ) ⊗≫
          W₁ ◁ η₀ ◁ τ.inv ⊗≫ 𝟙 _ := by
      rw [key, Iso.inv_hom_id]
      bicategory
    _ = 𝟙 _ ⊗≫ t.hom ▷ (W₂ ≫ g) ⊗≫ (β ≫ γ) ◁ w₂.hom ▷ g ⊗≫ β ◁ t₀.inv ▷ (l ≫ g) ⊗≫
          β ◁ Nl.inv ▷ g ⊗≫ β ◁ bl ◁ t₁.hom ▷ g ⊗≫ β ◁ w₃.inv ▷ (φ₂ ≫ g) ⊗≫
          β ◁ (w₃.hom ▷ (φ₂ ≫ g) ≫ (bl ≫ η₂) ◁ ν₂.hom) ⊗≫ ν₁.inv ▷ (η₂ ≫ g₂ ≫ φ) ⊗≫
          al ◁ t₂.inv ▷ (g₂ ≫ φ) ⊗≫ al ◁ Ng.inv ▷ φ ⊗≫ al ◁ ag ◁ t₃.hom ▷ φ ⊗≫
          w₁.inv ▷ (η₀ ≫ ψ ≫ φ) ⊗≫ W₁ ◁ η₀ ◁ τ.inv ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

end FurtherProofs.EmergentFermions
