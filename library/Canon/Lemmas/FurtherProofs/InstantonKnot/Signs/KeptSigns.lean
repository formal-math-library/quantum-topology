/-
Isometries which keep the signs of operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Neutral

/-!
# Isometries which keep signs

Let isometries of the unknowns and of the values carry a class of operators to itself.  They may
change all signs.  They keep the signs if they are squares of such isometries, for example
translations of a cylinder.  So signs which multiply also do so at other places of the cuts if one
gets there by translations.

## Main definitions

* `FurtherProofs.InstantonKnot.KeepsSigns a b 𝒟 σ`: the isometries `a` and `b` keep the signs `σ`
  of the operators in `𝒟`.
* `FurtherProofs.InstantonKnot.AreMoved l P Q Γ`: isometries carry the pieces `P` to `Q`.

## Main results

* `FurtherProofs.InstantonKnot.Orients.keepsSigns`: **squares** keep the signs.
* `FurtherProofs.InstantonKnot.Multiplies.of_areMoved`: signs which multiply.
-/

open Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The isometries `a` and `b` carry the operators in `𝒟` to such operators with the same signs. -/
structure KeepsSigns (a : E ≃ₗᵢ[ℝ] E) (b : F ≃ₗᵢ[ℝ] F) (𝒟 : Set (E →L[ℝ] F))
    (σ : BorderFunction E F) : Prop where
  mem {T : E →L[ℝ] F} : T ∈ 𝒟 → (b.symm : F →L[ℝ] F) ∘L T ∘L (a : E →L[ℝ] E) ∈ 𝒟
  sign_eq {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} :
    corner S ∈ 𝒟 → S.IsInvertible → σ (movedBy a b.symm S) = σ S

/-- **Squares** of isometries which keep a class keep its signs. -/
theorem Orients.keepsSigns [CompleteSpace E] [CompleteSpace F] {𝒟 : Set (E →L[ℝ] F)}
    {σ : BorderFunction E F} (hσ : Orients 𝒟 σ) (h𝒟 : IsOperatorClass 𝒟) {a c : E ≃ₗᵢ[ℝ] E}
    {b d : F ≃ₗᵢ[ℝ] F} (h : ∀ T ∈ 𝒟, (b.symm : F →L[ℝ] F) ∘L T ∘L (a : E →L[ℝ] E) ∈ 𝒟)
    (hc : ∀ x, a (a x) = c x) (hd : ∀ x, b (b x) = d x) : KeepsSigns c d 𝒟 σ := by
  obtain rfl : a.trans a = c := LinearIsometryEquiv.ext hc
  obtain rfl : b.trans b = d := LinearIsometryEquiv.ext hd
  refine ⟨fun hT => h _ (h _ hT), fun {p q S} hS hi => ?_⟩
  have h1 := isInvertible_movedBy (a := a) (b := b.symm) hi
  have h2 : corner (movedBy a b.symm S) ∈ 𝒟 := h _ hS
  have h3 : corner (movedBy a b.symm (movedBy a b.symm S)) ∈ 𝒟 := h _ h2
  refine (hσ.eq_mul_sign hS h3 hi (isInvertible_movedBy h1)).trans ?_
  rw [sign_movedBy_movedBy hi (h𝒟.sub_mem hS h2) (h𝒟.sub_mem h2 h3), mul_one]

private theorem isInvertible_of_movedBy {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a : E ≃ₗᵢ[ℝ] E} {b : F ≃ₗᵢ[ℝ] F}
    {S : E × U →L[ℝ] F × W} (h : (movedBy a b S).IsInvertible) : S.IsInvertible := by
  have h1 : movedBy a.symm b.symm (movedBy a b S) = S := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp [movedBy_apply]
  exact h1 ▸ isInvertible_movedBy h

private theorem mul_norm_le {X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : X →L[ℝ] Y} {g : Z →L[ℝ] W}
    (hf : ∀ x, ‖f x‖ = ‖x‖) (hg : ∀ x, ‖g x‖ = ‖x‖) : ‖f‖ * ‖g‖ ≤ 1 :=
  (mul_le_mul (f.opNorm_le_bound zero_le_one fun x => ((hf x).trans (one_mul _).symm).le)
    (g.opNorm_le_bound zero_le_one fun x => ((hg x).trans (one_mul _).symm).le)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem norm_prodCongr {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X ≃ₗᵢ[ℝ] X) (g : Y ≃ₗᵢ[ℝ] Y) (x : X × Y) :
    ‖(f.toContinuousLinearEquiv.prodCongr g.toContinuousLinearEquiv) x‖ = ‖x‖ :=
  congrArg₂ max (f.norm_map x.1) (g.norm_map x.2)

variable {ι : Type*} {l : Filter ι} {P Q : ι → Pieces E F (E × E) (F × F)}
  {Γ : Set ((E ≃ₗᵢ[ℝ] E) × (F ≃ₗᵢ[ℝ] F))}

/-- Isometries in `Γ` carry the pieces `P` to the pieces `Q`. -/
def AreMoved (l : Filter ι) (P Q : ι → Pieces E F (E × E) (F × F))
    (Γ : Set ((E ≃ₗᵢ[ℝ] E) × (F ≃ₗᵢ[ℝ] F))) : Prop :=
  ∃ g₁ ∈ Γ, ∃ g₂ ∈ Γ, ∀ᶠ i in l, ∃ g ∈ Γ, (P i).IsCarried (Q i) g.1.toContinuousLinearEquiv
    g.2.toContinuousLinearEquiv
    (g₁.1.toContinuousLinearEquiv.prodCongr g₂.1.toContinuousLinearEquiv)
    (g₁.2.toContinuousLinearEquiv.prodCongr g₂.2.toContinuousLinearEquiv)

/-- The isometries in `Γ` keep the signs `σ` of the operators in `𝒟`. -/
def AreKept (Γ : Set ((E ≃ₗᵢ[ℝ] E) × (F ≃ₗᵢ[ℝ] F))) (𝒟 : Set (E →L[ℝ] F))
    (σ : BorderFunction E F) : Prop := ∀ g ∈ Γ, KeepsSigns g.1 g.2 𝒟 σ

variable {χ : ℤ} {𝒟 𝒟₁ 𝒟₂ : Set (E →L[ℝ] F)} {σ σ₁ σ₂ : BorderFunction E F}

/-- **Signs which multiply** also do so at other places of the cuts if one gets there by isometries
which keep the signs. -/
theorem Multiplies.of_areMoved [CompleteSpace E] [CompleteSpace F]
    (h : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (hP : IsExhausting l P) (hPQ : AreMoved l P Q Γ)
    (hσ : AreKept Γ 𝒟 σ) (h₁ : AreKept Γ 𝒟₁ σ₁) (h₂ : AreKept Γ 𝒟₂ σ₂) :
    Multiplies l Q χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂ := by
  obtain ⟨⟨a₁, b₁⟩, hg₁, ⟨a₂, b₂⟩, hg₂, hPQ⟩ := hPQ
  replace h₁ := h₁ _ hg₁
  replace h₂ := h₂ _ hg₂
  dsimp only at h₁ h₂ hPQ
  intro p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
  have j₁ := isInvertible_movedBy (a := a₁) (b := b₁.symm) i₁
  have j₂ := isInvertible_movedBy (a := a₂) (b := b₂.symm) i₂
  have k₁ : corner (movedBy a₁ b₁.symm S₁) ∈ 𝒟₁ := h₁.mem hS₁
  have k₂ : corner (movedBy a₂ b₂.symm S₂) ∈ 𝒟₂ := h₂.mem hS₂
  obtain ⟨ε, hε, h3⟩ := h _ _ k₁ k₂ j₁ j₂
  obtain ⟨ε', hε', h4⟩ := hP.exists_isInvertible_glued (isInvertible_together j₁ j₂)
  refine ⟨min ε ε', lt_min hε hε', ?_⟩
  filter_upwards [h3, h4, hPQ] with i h3 h4 ⟨⟨a, b⟩, hg, h5⟩ T hT hs
  replace hσ := hσ _ hg
  dsimp only at hσ h5
  have h6 := hs.carried h5.symm (lt_min hε hε').le
    (mul_norm_le (norm_prodCongr b₁.symm b₂.symm) a.norm_map)
      (mul_norm_le b.symm.norm_map (norm_prodCongr a₁ a₂))
  rw [one_mul] at h6
  have h7 : (P i).glued ((b.symm : F →L[ℝ] F) ∘L T ∘L (a : E →L[ℝ] E))
      (together (movedBy a₁ b₁.symm S₁) (movedBy a₂ b₂.symm S₂)) =
        movedBy a b.symm ((Q i).glued T (together S₁ S₂)) := by
    have h7 := h5.symm.glued_eq T (together S₁ S₂)
    exact (congrArg ((P i).glued _) (carried_together a₁.symm.toContinuousLinearEquiv
      b₁.symm.toContinuousLinearEquiv a₂.symm.toContinuousLinearEquiv
        b₂.symm.toContinuousLinearEquiv S₁ S₂)).trans h7
  have h8 := h3 _ (hσ.mem hT) (h6.mono (min_le_left _ _))
  have h9 := h4 ((b.symm : F →L[ℝ] F) ∘L T ∘L (a : E →L[ℝ] E)) (h6.mono (min_le_right _ _))
  rw [h7] at h8 h9
  have h10 : corner ((Q i).glued T (together S₁ S₂)) ∈ 𝒟 := by rwa [Pieces.corner_glued]
  rwa [hσ.sign_eq h10 (isInvertible_of_movedBy h9), h₁.sign_eq hS₁ i₁, h₂.sign_eq hS₂ i₂] at h8

end FurtherProofs.InstantonKnot
