/-
Signs of glued operators for cuts which are close to each other.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ClosePieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovedSigns

/-!
# Products of signs for close cuts

The sections over manifolds with long necks may be cut in two ways which differ by less and less as
the necks grow.  Then signs which multiply when operators are glued in one way do so in the other
way.

## Main result

* `FurtherProofs.InstantonKnot.Multiplies.of_isClose`
-/

open Filter

namespace FurtherProofs.InstantonKnot

variable {ι : Type*} {l : Filter ι} {E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace E] [CompleteSpace F]
  [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]
  {P P' : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {χ : ℤ} {𝒟 : Set (E →L[ℝ] F)}
  {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ : BorderFunction E F}
  {σ₁ : BorderFunction E₁ F₁} {σ₂ : BorderFunction E₂ F₂}

omit [CompleteSpace E] [CompleteSpace F] in
private theorem isOperatorClass_singleton {p q : ℕ}
    {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : S.IsInvertible) :
    IsOperatorClass {corner S} where
  sub_mem := by
    rintro _ _ rfl rfl
    rw [sub_self]
    exact zero_mem _
  exists_isInvertible := ⟨p, q, S, rfl, hS⟩

/-- **Signs which multiply** do so for other cuts which are close. -/
theorem Multiplies.of_isClose (h : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (h𝒟 : IsOperatorClass 𝒟)
    (hσ : Orients 𝒟 σ) (hσ₁ : Orients 𝒟₁ σ₁) (hσ₂ : Orients 𝒟₂ σ₂) (hP : IsExhausting l P)
    (hPP' : ∀ η > 0, ∀ᶠ i in l, (P i).IsClose (P' i) η) : Multiplies l P' χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂ := by
  intro p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
  have h₁ : Orients {corner S₁} σ₁ := ⟨fun h h' => hσ₁.mul_eq_sign (h ▸ hS₁) (h' ▸ hS₁)⟩
  have h₂ : Orients {corner S₂} σ₂ := ⟨fun h h' => hσ₂.mul_eq_sign (h ▸ hS₂) (h' ▸ hS₂)⟩
  have h1 : Orientation.IsGlued l P (fun _ _ _ => χ) (fun _ => hσ.orientation h𝒟)
      (h₁.orientation (isOperatorClass_singleton i₁))
      (h₂.orientation (isOperatorClass_singleton i₂)) := by
    intro z₁ z₂ m₁ n₁ m₂ n₂ R₁ R₂ e₁ e₂ j₁ j₂
    obtain ⟨δ, hδ, h1⟩ := h R₁ R₂ (e₁.trans z₁.2 ▸ hS₁) (e₂.trans z₂.2 ▸ hS₂) j₁ j₂
    rw [e₁, e₂] at h1
    exact ⟨δ, hδ, h1.mono fun i h z hz => (h z.1 z.2 hz).trans (mul_assoc _ _ _).symm⟩
  obtain ⟨δ, hδ, h2⟩ := h1.of_isClose hP hPP' ⟨_, rfl⟩ ⟨_, rfl⟩ p₁ q₁ p₂ q₂ S₁ S₂ rfl rfl i₁ i₂
  exact ⟨δ, hδ, h2.mono fun i h T hT hs => (h ⟨T, hT⟩ hs).trans (mul_assoc _ _ _)⟩

end FurtherProofs.InstantonKnot
