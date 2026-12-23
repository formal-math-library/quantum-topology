/-
Pasting equations of a bicategory for the middle of the shuffle of two objects past two.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PentagonMates

/-!
# The middle of a pasting equation

* `FurtherProofs.EmergentFermions.TwoTwo.core_middle`: a mate of a 2-cell, written with its
  conjugate.
* `FurtherProofs.EmergentFermions.TwoTwo.core_middles`: the middle parts of the two sides of the
  shuffle polytope of two objects past two agree, over plain cells of a bicategory.
-/

universe w v u

open CategoryTheory Bicategory

namespace FurtherProofs.EmergentFermions.TwoTwo

variable {Q : Type u} [Bicategory.{w, v} Q]

/-- If the conjugate `κ` of a 2-cell cancels against its mate `μ`, then the inverse of `μ`, moved to
the other side of two equivalences, is the inverse of `κ`, moved past a third one. -/
theorem core_middle {s₀ s₁ s₂ s₃ s₄ : Q} {z : s₀ ⟶ s₁} {z' : s₁ ⟶ s₀} {N₈ : s₁ ⟶ s₂}
    {N₁₂ : s₂ ⟶ s₃} {A : s₃ ⟶ s₂} {N₁₃ : s₀ ⟶ s₄} {B : s₄ ⟶ s₀} {N₁₄ : s₄ ⟶ s₃}
    (uz : 𝟙 s₀ ≅ z ≫ z') (cz : z' ≫ z ⟶ 𝟙 s₁) (uA : 𝟙 s₃ ≅ A ≫ N₁₂) (cA : N₁₂ ≫ A ⟶ 𝟙 s₂)
    (cB : N₁₃ ≫ B ≅ 𝟙 s₀) (μ : N₁₄ ≫ A ≅ B ≫ z ≫ N₈) (κ : (z' ≫ N₁₃) ≫ N₁₄ ≅ N₈ ≫ N₁₂)
    (hz : uz.hom ▷ z ⊗≫ z ◁ cz = (λ_ z).hom ≫ (ρ_ z).inv)
    (hA : N₁₂ ◁ uA.hom ⊗≫ cA ▷ N₁₂ = (ρ_ N₁₂).hom ≫ (λ_ N₁₂).inv)
    (h : κ.hom ▷ A ⊗≫ N₈ ◁ cA ⊗≫ 𝟙 N₈ =
      𝟙 _ ⊗≫ (z' ≫ N₁₃) ◁ μ.hom ⊗≫ (z' ◁ cB.hom) ▷ (z ≫ N₈) ⊗≫ cz ▷ N₈ ⊗≫ 𝟙 N₈) :
    𝟙 (z ≫ N₈ ≫ N₁₂) ⊗≫ cB.inv ▷ (z ≫ N₈ ≫ N₁₂) ⊗≫ N₁₃ ◁ μ.inv ▷ N₁₂ ⊗≫
        (N₁₃ ≫ N₁₄) ◁ uA.inv ⊗≫ 𝟙 (N₁₃ ≫ N₁₄) =
      𝟙 (z ≫ N₈ ≫ N₁₂) ⊗≫ z ◁ κ.inv ⊗≫ uz.inv ▷ (N₁₃ ≫ N₁₄) ⊗≫ 𝟙 (N₁₃ ≫ N₁₄) := by
  have hκ : κ.hom = 𝟙 _ ⊗≫ (z' ≫ N₁₃ ≫ N₁₄) ◁ uA.hom ⊗≫ (z' ≫ N₁₃) ◁ μ.hom ▷ N₁₂ ⊗≫
      (z' ◁ cB.hom) ▷ (z ≫ N₈ ≫ N₁₂) ⊗≫ cz ▷ (N₈ ≫ N₁₂) ⊗≫ 𝟙 (N₈ ≫ N₁₂) := by
    calc
      _ = 𝟙 _ ⊗≫ κ.hom ⊗≫ N₈ ◁ (N₁₂ ◁ uA.hom ⊗≫ cA ▷ N₁₂) ⊗≫ 𝟙 (N₈ ≫ N₁₂) := by
        rw [hA]; bicategory
      _ = 𝟙 _ ⊗≫ (κ.hom ▷ 𝟙 s₃ ≫ (N₈ ≫ N₁₂) ◁ uA.hom) ⊗≫ N₈ ◁ cA ▷ N₁₂ ⊗≫ 𝟙 (N₈ ≫ N₁₂) := by
        bicategory
      _ = 𝟙 _ ⊗≫ (z' ≫ N₁₃ ≫ N₁₄) ◁ uA.hom ⊗≫ (κ.hom ▷ A ⊗≫ N₈ ◁ cA ⊗≫ 𝟙 N₈) ▷ N₁₂ ⊗≫
          𝟙 (N₈ ≫ N₁₂) := by rw [← whisker_exchange]; bicategory
      _ = _ := by rw [h]; bicategory
  have hz' := FarTopology.Fusion.core_unit_inv_eq_counit uz cz hz
  calc
    _ = 𝟙 (z ≫ N₈ ≫ N₁₂) ⊗≫ z ◁ (κ.inv ≫ κ.hom) ⊗≫ cB.inv ▷ (z ≫ N₈ ≫ N₁₂) ⊗≫
        N₁₃ ◁ μ.inv ▷ N₁₂ ⊗≫ (N₁₃ ≫ N₁₄) ◁ uA.inv ⊗≫ 𝟙 (N₁₃ ≫ N₁₄) := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 (z ≫ N₈ ≫ N₁₂) ⊗≫ z ◁ κ.inv ⊗≫ (z ≫ z') ◁ (𝟙 (N₁₃ ≫ N₁₄) ⊗≫
          (N₁₃ ≫ N₁₄) ◁ uA.hom ⊗≫ N₁₃ ◁ μ.hom ▷ N₁₂ ⊗≫ cB.hom ▷ (z ≫ N₈ ≫ N₁₂) ⊗≫
          𝟙 (z ≫ N₈ ≫ N₁₂)) ⊗≫ (𝟙 ((z ≫ z') ≫ z) ⊗≫ z ◁ cz ⊗≫ 𝟙 z) ▷ (N₈ ≫ N₁₂) ⊗≫
        cB.inv ▷ (z ≫ N₈ ≫ N₁₂) ⊗≫ N₁₃ ◁ μ.inv ▷ N₁₂ ⊗≫ (N₁₃ ≫ N₁₄) ◁ uA.inv ⊗≫
        𝟙 (N₁₃ ≫ N₁₄) := by
      rw [hκ]; bicategory
    _ = 𝟙 (z ≫ N₈ ≫ N₁₂) ⊗≫ z ◁ κ.inv ⊗≫ ((z ≫ z') ◁ (𝟙 (N₁₃ ≫ N₁₄) ⊗≫
          (N₁₃ ≫ N₁₄) ◁ uA.hom ⊗≫ N₁₃ ◁ μ.hom ▷ N₁₂ ⊗≫ cB.hom ▷ (z ≫ N₈ ≫ N₁₂) ⊗≫
          𝟙 (z ≫ N₈ ≫ N₁₂)) ≫ uz.inv ▷ (z ≫ N₈ ≫ N₁₂)) ⊗≫
        cB.inv ▷ (z ≫ N₈ ≫ N₁₂) ⊗≫ N₁₃ ◁ μ.inv ▷ N₁₂ ⊗≫ (N₁₃ ≫ N₁₄) ◁ uA.inv ⊗≫
        𝟙 (N₁₃ ≫ N₁₄) := by
      rw [← hz']; bicategory
    _ = 𝟙 (z ≫ N₈ ≫ N₁₂) ⊗≫ z ◁ κ.inv ⊗≫ uz.inv ▷ (N₁₃ ≫ N₁₄) ⊗≫
        (N₁₃ ≫ N₁₄) ◁ uA.hom ⊗≫ N₁₃ ◁ μ.hom ▷ N₁₂ ⊗≫ (cB.hom ≫ cB.inv) ▷ (z ≫ N₈ ≫ N₁₂) ⊗≫
          N₁₃ ◁ μ.inv ▷ N₁₂ ⊗≫ (N₁₃ ≫ N₁₄) ◁ uA.inv ⊗≫ 𝟙 (N₁₃ ≫ N₁₄) := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 (z ≫ N₈ ≫ N₁₂) ⊗≫ z ◁ κ.inv ⊗≫ uz.inv ▷ (N₁₃ ≫ N₁₄) ⊗≫
        (N₁₃ ≫ N₁₄) ◁ uA.hom ⊗≫ N₁₃ ◁ (μ.hom ≫ μ.inv) ▷ N₁₂ ⊗≫
          (N₁₃ ≫ N₁₄) ◁ uA.inv ⊗≫ 𝟙 (N₁₃ ≫ N₁₄) := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 (z ≫ N₈ ≫ N₁₂) ⊗≫ z ◁ κ.inv ⊗≫ uz.inv ▷ (N₁₃ ≫ N₁₄) ⊗≫
        (N₁₃ ≫ N₁₄) ◁ (uA.hom ≫ uA.inv) ⊗≫ 𝟙 (N₁₃ ≫ N₁₄) := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The middle parts of the two sides consist of the same cells in a different order. -/
theorem core_middles {s₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ l₁ l₂ d₁ d₂ d₃ d₄ d₅ e₁ e₂ e₃ e₄ e₅ e₆ e₇ : Q}
    {K₁ : s₀ ⟶ s₁} {c₁ : s₁ ⟶ s₂} {H₁ : s₂ ⟶ s₃} {N₁ : s₃ ⟶ s₄} {N₂ : s₄ ⟶ s₅} {k₂ : s₅ ⟶ s₆}
    {c₂ : s₆ ⟶ s₇} {h₂ : s₇ ⟶ s₈} {l : s₃ ⟶ l₁} {m : l₁ ⟶ l₂} {r : l₂ ⟶ s₅}
    {k₃ : s₄ ⟶ d₁} {N₃ : d₁ ⟶ s₆} {N₄ : s₂ ⟶ d₂} {h₃ : d₂ ⟶ s₄} {k₄ : d₂ ⟶ d₃} {h₄ : d₃ ⟶ d₁}
    {N₅ : s₁ ⟶ d₄} {N₆ : d₄ ⟶ d₅} {N₇ : d₅ ⟶ d₂} {k₅ : d₅ ⟶ e₁} {N₈ : e₁ ⟶ d₃}
    {f₁ : s₀ ⟶ e₂} {k₆ : e₂ ⟶ d₄} {N₉ : d₁ ⟶ e₃} {N₁₀ : e₃ ⟶ e₄} {N₁₁ : e₄ ⟶ s₇}
    {h₅ : e₄ ⟶ e₅} {t : e₅ ⟶ s₈} {N₁₂ : d₃ ⟶ e₆} {h₆ : e₆ ⟶ e₃} {e₈ e₉ f₀ : Q}
    {z' : e₁ ⟶ e₇} {N₁₃ : e₇ ⟶ e₈} {N₁₄ : e₈ ⟶ e₆} {N₁₅ : e₆ ⟶ e₈} {hh : e₈ ⟶ e₉}
    {t₄ : e₉ ⟶ e₅} {f₂ : e₂ ⟶ f₀} {kk : f₀ ⟶ e₇} {z : e₇ ⟶ e₁}
    (φ : l ≫ m ≫ r ⟶ N₁ ≫ N₂) (β₁ : N₂ ≫ k₂ ⟶ k₃ ≫ N₃) (β₂ : H₁ ≫ N₁ ⟶ N₄ ≫ h₃)
    (β₃ : h₃ ≫ k₃ ⟶ k₄ ≫ h₄) (β₄ : c₁ ≫ N₄ ⟶ N₅ ≫ N₆ ≫ N₇) (β₅ : N₇ ≫ k₄ ⟶ k₅ ≫ N₈)
    (β₆ : K₁ ≫ N₅ ⟶ f₁ ≫ k₆) (β₇ : N₃ ≫ c₂ ⟶ N₉ ≫ N₁₀ ≫ N₁₁) (β₈ : N₁₁ ≫ h₂ ⟶ h₅ ≫ t)
    (β₉ : h₄ ≫ N₉ ⟶ N₁₂ ≫ h₆) (κ : N₈ ≫ N₁₂ ⟶ (z' ≫ N₁₃) ≫ N₁₄)
    (ρh : h₆ ≫ N₁₀ ≫ h₅ ⟶ N₁₅ ≫ hh ≫ t₄) (ch : N₁₄ ≫ N₁₅ ⟶ 𝟙 e₈)
    (ρk : k₆ ≫ N₆ ≫ k₅ ⟶ f₂ ≫ kk ≫ z) (cz : z ≫ z' ⟶ 𝟙 e₇) (M : z ≫ N₈ ≫ N₁₂ ⟶ N₁₃ ≫ N₁₄)
    (hM : M = 𝟙 (z ≫ N₈ ≫ N₁₂) ⊗≫ z ◁ κ ⊗≫ cz ▷ (N₁₃ ≫ N₁₄) ⊗≫ 𝟙 (N₁₃ ≫ N₁₄)) :
    𝟙 (K₁ ≫ c₁ ≫ H₁ ≫ l ≫ m ≫ r ≫ k₂ ≫ c₂ ≫ h₂) ⊗≫
      (K₁ ≫ c₁) ◁ (𝟙 (H₁ ≫ l ≫ m ≫ r ≫ k₂) ⊗≫ H₁ ◁ φ ▷ k₂ ⊗≫ β₂ ▷ (N₂ ≫ k₂) ⊗≫
        (N₄ ≫ h₃) ◁ β₁ ⊗≫ N₄ ◁ β₃ ▷ N₃ ⊗≫ 𝟙 (N₄ ≫ k₄ ≫ h₄ ≫ N₃)) ▷ (c₂ ≫ h₂) ⊗≫
      (𝟙 (K₁ ≫ c₁ ≫ N₄ ≫ k₄) ⊗≫ K₁ ◁ β₄ ▷ k₄ ⊗≫ (K₁ ≫ N₅ ≫ N₆) ◁ β₅ ⊗≫
        β₆ ▷ (N₆ ≫ k₅ ≫ N₈) ⊗≫ 𝟙 (f₁ ≫ k₆ ≫ N₆ ≫ k₅ ≫ N₈)) ▷ (h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
      f₁ ◁ ρk ▷ (N₈ ≫ h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
      (f₁ ≫ f₂ ≫ kk ≫ z ≫ N₈) ◁ (𝟙 (h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫ h₄ ◁ β₇ ▷ h₂ ⊗≫
        (h₄ ≫ N₉ ≫ N₁₀) ◁ β₈ ⊗≫ β₉ ▷ (N₁₀ ≫ h₅ ≫ t) ⊗≫ 𝟙 (N₁₂ ≫ h₆ ≫ N₁₀ ≫ h₅ ≫ t)) ⊗≫
      (f₁ ≫ f₂ ≫ kk) ◁ M ▷ (h₆ ≫ N₁₀ ≫ h₅ ≫ t) ⊗≫
      (f₁ ≫ f₂ ≫ kk ≫ N₁₃ ≫ N₁₄) ◁ ρh ▷ t ⊗≫ (f₁ ≫ f₂ ≫ kk ≫ N₁₃) ◁ ch ▷ (hh ≫ t₄ ≫ t) ⊗≫
      𝟙 (f₁ ≫ f₂ ≫ kk ≫ N₁₃ ≫ hh ≫ t₄ ≫ t) =
    𝟙 (K₁ ≫ c₁ ≫ H₁ ≫ l ≫ m ≫ r ≫ k₂ ≫ c₂ ≫ h₂) ⊗≫ (K₁ ≫ c₁ ≫ H₁) ◁ φ ▷ (k₂ ≫ c₂ ≫ h₂) ⊗≫
      (K₁ ≫ c₁ ≫ H₁ ≫ N₁) ◁ β₁ ▷ (c₂ ≫ h₂) ⊗≫ (K₁ ≫ c₁) ◁ β₂ ▷ (k₃ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
      (K₁ ≫ c₁ ≫ N₄) ◁ β₃ ▷ (N₃ ≫ c₂ ≫ h₂) ⊗≫ K₁ ◁ β₄ ▷ (k₄ ≫ h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
      (K₁ ≫ N₅ ≫ N₆) ◁ β₅ ▷ (h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
      β₆ ▷ (N₆ ≫ k₅ ≫ N₈ ≫ h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
      (f₁ ≫ k₆ ≫ N₆ ≫ k₅ ≫ N₈ ≫ h₄) ◁ β₇ ▷ h₂ ⊗≫
      (f₁ ≫ k₆ ≫ N₆ ≫ k₅ ≫ N₈ ≫ h₄ ≫ N₉ ≫ N₁₀) ◁ β₈ ⊗≫
      (f₁ ≫ k₆ ≫ N₆ ≫ k₅ ≫ N₈) ◁ β₉ ▷ (N₁₀ ≫ h₅ ≫ t) ⊗≫
      (f₁ ≫ k₆ ≫ N₆ ≫ k₅) ◁ κ ▷ (h₆ ≫ N₁₀ ≫ h₅ ≫ t) ⊗≫
      (f₁ ≫ k₆ ≫ N₆ ≫ k₅ ≫ z' ≫ N₁₃ ≫ N₁₄) ◁ ρh ▷ t ⊗≫
      (f₁ ≫ k₆ ≫ N₆ ≫ k₅ ≫ z' ≫ N₁₃) ◁ ch ▷ (hh ≫ t₄ ≫ t) ⊗≫
      f₁ ◁ ρk ▷ (z' ≫ N₁₃ ≫ hh ≫ t₄ ≫ t) ⊗≫ (f₁ ≫ f₂ ≫ kk) ◁ cz ▷ (N₁₃ ≫ hh ≫ t₄ ≫ t) ⊗≫
      𝟙 (f₁ ≫ f₂ ≫ kk ≫ N₁₃ ≫ hh ≫ t₄ ≫ t) := by
  subst hM
  generalize hx : 𝟙 (h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫ h₄ ◁ β₇ ▷ h₂ ⊗≫ (h₄ ≫ N₉ ≫ N₁₀) ◁ β₈ ⊗≫
    β₉ ▷ (N₁₀ ≫ h₅ ≫ t) ⊗≫ 𝟙 (N₁₂ ≫ h₆ ≫ N₁₀ ≫ h₅ ≫ t) = x
  generalize hy : 𝟙 ((N₁₃ ≫ N₁₄) ≫ h₆ ≫ N₁₀ ≫ h₅ ≫ t) ⊗≫ (N₁₃ ≫ N₁₄) ◁ ρh ▷ t ⊗≫
    N₁₃ ◁ ch ▷ (hh ≫ t₄ ≫ t) ⊗≫ 𝟙 (N₁₃ ≫ hh ≫ t₄ ≫ t) = y
  symm
  calc
    _ = 𝟙 (K₁ ≫ c₁ ≫ H₁ ≫ l ≫ m ≫ r ≫ k₂ ≫ c₂ ≫ h₂) ⊗≫
          (K₁ ≫ c₁ ≫ H₁) ◁ φ ▷ (k₂ ≫ c₂ ≫ h₂) ⊗≫
        (K₁ ≫ c₁) ◁ ((H₁ ≫ N₁) ◁ β₁ ≫ β₂ ▷ (k₃ ≫ N₃)) ▷ (c₂ ≫ h₂) ⊗≫
        (K₁ ≫ c₁ ≫ N₄) ◁ β₃ ▷ (N₃ ≫ c₂ ≫ h₂) ⊗≫ K₁ ◁ β₄ ▷ (k₄ ≫ h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
        (K₁ ≫ N₅ ≫ N₆) ◁ β₅ ▷ (h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
        β₆ ▷ (N₆ ≫ k₅ ≫ N₈ ≫ h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
        f₁ ◁ ((k₆ ≫ N₆ ≫ k₅) ◁ (𝟙 (N₈ ≫ h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫ N₈ ◁ x ⊗≫
          κ ▷ (h₆ ≫ N₁₀ ≫ h₅ ≫ t) ⊗≫ z' ◁ y ⊗≫ 𝟙 (z' ≫ N₁₃ ≫ hh ≫ t₄ ≫ t)) ≫
            ρk ▷ (z' ≫ N₁₃ ≫ hh ≫ t₄ ≫ t)) ⊗≫
        (f₁ ≫ f₂ ≫ kk) ◁ cz ▷ (N₁₃ ≫ hh ≫ t₄ ≫ t) ⊗≫
        𝟙 (f₁ ≫ f₂ ≫ kk ≫ N₁₃ ≫ hh ≫ t₄ ≫ t) := by rw [← hx, ← hy]; bicategory
    _ = 𝟙 (K₁ ≫ c₁ ≫ H₁ ≫ l ≫ m ≫ r ≫ k₂ ≫ c₂ ≫ h₂) ⊗≫
          (K₁ ≫ c₁ ≫ H₁) ◁ φ ▷ (k₂ ≫ c₂ ≫ h₂) ⊗≫
        (K₁ ≫ c₁) ◁ (β₂ ▷ (N₂ ≫ k₂) ≫ (N₄ ≫ h₃) ◁ β₁) ▷ (c₂ ≫ h₂) ⊗≫
        (K₁ ≫ c₁ ≫ N₄) ◁ β₃ ▷ (N₃ ≫ c₂ ≫ h₂) ⊗≫ K₁ ◁ β₄ ▷ (k₄ ≫ h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
        (K₁ ≫ N₅ ≫ N₆) ◁ β₅ ▷ (h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
        β₆ ▷ (N₆ ≫ k₅ ≫ N₈ ≫ h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
        f₁ ◁ ρk ▷ (N₈ ≫ h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
        (f₁ ≫ f₂ ≫ kk ≫ z ≫ N₈) ◁ x ⊗≫ (f₁ ≫ f₂ ≫ kk ≫ z) ◁ κ ▷ (h₆ ≫ N₁₀ ≫ h₅ ≫ t) ⊗≫
        (f₁ ≫ f₂ ≫ kk) ◁ ((z ≫ z') ◁ y ≫ cz ▷ (N₁₃ ≫ hh ≫ t₄ ≫ t)) ⊗≫
        𝟙 (f₁ ≫ f₂ ≫ kk ≫ N₁₃ ≫ hh ≫ t₄ ≫ t) := by
      rw [whisker_exchange β₂, whisker_exchange ρk]; bicategory
    _ = _ := by rw [whisker_exchange cz, ← hy]; bicategory

end FurtherProofs.EmergentFermions.TwoTwo
