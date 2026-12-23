/-
Complex signs of direct sums.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexTogether
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Sums

/-!
# Complex signs of direct sums

The complex sign of a direct sum is the product of the complex signs of its summands.
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [CompleteSpace F₂] {a : E ≃L[ℝ] E₁ × E₂} {b : F ≃L[ℝ] F₁ × F₂}

variable {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {J₁ : E₁ →L[ℝ] E₁} {J₁' : F₁ →L[ℝ] F₁}
  {J₂ : E₂ →L[ℝ] E₂} {J₂' : F₂ →L[ℝ] F₂} {𝒟 : Set (E →L[ℝ] F)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)}
  {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ : BorderFunction E F}

/-- **The complex sign of a direct sum** is the product of the complex signs. -/
theorem isSum_complexSigns (hJ₁ : J₁ ∘L J₁ = -.id ℝ E₁) (hJ₁' : J₁' ∘L J₁' = -.id ℝ F₁)
    (hJ₂ : J₂ ∘L J₂ = -.id ℝ E₂) (hJ₂' : J₂' ∘L J₂' = -.id ℝ F₂)
    (ha : ∀ u, a (J u) = J₁.prodMap J₂ (a u)) (hb : ∀ v, b (J' v) = J₁'.prodMap J₂' (b v))
    (h₁ : ∀ T ∈ 𝒟₁, IsAlmostComplex J₁ J₁' T) (h₂ : ∀ T ∈ 𝒟₂, IsAlmostComplex J₂ J₂' T)
    (h𝒟 : IsOperatorClass 𝒟) (hσ : Orients 𝒟 σ) (hσ' : IsMultiple 1 𝒟 σ (complexSigns J J'))
    (h : ∀ {T₁ T₂}, T₁ ∈ 𝒟₁ → T₂ ∈ 𝒟₂ → T₁.prodMap T₂ ∈ carriedClass a b 𝒟) :
    IsSum 𝒟₁ (complexSigns J₁ J₁') 𝒟₂ (complexSigns J₂ J₂') (carriedClass a b 𝒟)
      (σ.carried a b) where
  orients := hσ.carried h𝒟
  prodMap_mem := h
  together_eq {p₁ q₁ p₂ q₂ S₁ S₂} c₁ c₂ i₁ i₂ := by
    have c := (corner_together (S₁ := S₁) (S₂ := S₂)).symm ▸ (h₁ _ c₁).prodMap (h₂ _ c₂)
    have m := (corner_together (S₁ := S₁) (S₂ := S₂)).symm ▸ h c₁ c₂
    have i := isInvertible_together i₁ i₂
    have e := complexSign_padded_together hJ₁ hJ₁' hJ₂ hJ₂' i₁ i₂ (h₁ _ c₁) (h₂ _ c₂)
    refine Eq.trans ?_ e
    generalize together S₁ S₂ = S at c m i ⊢
    have h3 := isMultiple_complexSigns (𝒟 := {corner S}) (a := a.symm) (b := b.symm) (K := J)
      (K' := J') (prodMap_comp_self hJ₁ hJ₂) (prodMap_comp_self hJ₁' hJ₂')
      (fun u => a.injective (by simp [ha])) (fun v => b.injective (by simp [hb]))
      (fun T hT => hT ▸ c) S rfl i
    have h4 := hσ' _ (corner_carried_symm_mem m) (isInvertible_carried i)
    rw [one_mul] at h3 h4
    exact h4.symm.trans h3

end FurtherProofs.InstantonKnot
