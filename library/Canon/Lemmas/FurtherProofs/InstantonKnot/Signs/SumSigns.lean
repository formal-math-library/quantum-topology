/-
Signs of direct sums of operators over a cylinder, of any index.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SignedLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Sums

/-!
# Direct sums over a cylinder

Let operators over a cylinder be direct sums of operators of two kinds.  Then products of coherent
signs of the summands are coherent signs of the sums.  If the second summands have odd index, a
further sign comes from the order of the summands.

## Main definition

* `FurtherProofs.InstantonKnot.AreSumSigns c 𝒟₁ σ₁ 𝒟₂ σ₂ σ`: the signs `σ` of direct sums are
  products, up to the sign `c`.

## Main results

* `FurtherProofs.InstantonKnot.IsGlueing.multiplies_of_areSumSigns`: **the signs of direct sums
  multiply** when operators are glued.
* `FurtherProofs.InstantonKnot.IsSignedLine.exists_beside`: **coherent signs of direct sums.**
* `FurtherProofs.InstantonKnot.IsSignedLine.exists_second`: **coherent signs of the second
  summands** are determined by those of the sums and of the first summands.
-/

open Filter
open private exists_sign_beside from Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Sums

namespace FurtherProofs.InstantonKnot

variable {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂]

/-- The signs `σ` of direct sums of operators in `𝒟₁` and in `𝒟₂` are products, up to the order of
the further unknowns and equations and up to the sign `c`. -/
def AreSumSigns (c : ℤ) (𝒟₁ : Set (E₁ →L[ℝ] F₁)) (σ₁ : BorderFunction E₁ F₁)
    (𝒟₂ : Set (E₂ →L[ℝ] F₂)) (σ₂ : BorderFunction E₂ F₂)
    (σ : BorderFunction (E₁ × E₂) (F₁ × F₂)) : Prop :=
  ∀ ⦃p₁ q₁ p₂ q₂ : ℕ⦄ (S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ))
    (S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)), corner S₁ ∈ 𝒟₁ → corner S₂ ∈ 𝒟₂ →
      S₁.IsInvertible → S₂.IsInvertible →
        σ (together S₁ S₂) = (-1) ^ (p₁ * (p₂ + q₂)) * (c * (σ₁ S₁ * σ₂ S₂))

variable [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]

/-- **Signs of direct sums exist**, and one sign may be prescribed. -/
theorem IsOperatorClass.exists_areSumSigns {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Set (E₂ →L[ℝ] F₂)}
    {𝒟 : Set (E₁ × E₂ →L[ℝ] F₁ × F₂)} {σ₁ : BorderFunction E₁ F₁} {σ₂ : BorderFunction E₂ F₂}
    {c : ℤ} (h𝒟 : IsOperatorClass 𝒟) (h₁ : IsOperatorClass 𝒟₁) (h₂ : IsOperatorClass 𝒟₂)
    (hσ₁ : Orients 𝒟₁ σ₁) (hσ₂ : Orients 𝒟₂ σ₂)
    (h : ∀ {T₁ T₂}, T₁ ∈ 𝒟₁ → T₂ ∈ 𝒟₂ → T₁.prodMap T₂ ∈ 𝒟) (hc : c * c = 1) :
    ∃ σ, Orients 𝒟 σ ∧ AreSumSigns c 𝒟₁ σ₁ 𝒟₂ σ₂ σ := by
  obtain ⟨m₁, n₁, R₁, hR₁, j₁⟩ := h₁.exists_isInvertible
  obtain ⟨m₂, n₂, R₂, hR₂, j₂⟩ := h₂.exists_isInvertible
  have h3 {p₁ q₁ p₂ q₂ : ℕ} {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
      {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)} (hS₁ : corner S₁ ∈ 𝒟₁)
      (hS₂ : corner S₂ ∈ 𝒟₂) : corner (E := E₁ × E₂) (F := F₁ × F₂) (together S₁ S₂) ∈ 𝒟 := by
    rw [corner_together]
    exact h hS₁ hS₂
  have e₁ := hσ₁.mul_self hR₁ j₁
  have e₂ := hσ₂.mul_self hR₂ j₂
  have e₃ := neg_one_pow_mul_self (m₁ * (m₂ + n₂))
  obtain ⟨σ, hσ, h4⟩ := h𝒟.exists_orients (h3 hR₁ hR₂) (isInvertible_together j₁ j₂)
    (s := (-1) ^ (m₁ * (m₂ + n₂)) * (c * (σ₁ R₁ * σ₂ R₂))) (by
      linear_combination (c * c * (σ₁ R₁ * σ₁ R₁) * (σ₂ R₂ * σ₂ R₂)) * e₃ +
        ((σ₁ R₁ * σ₁ R₁) * (σ₂ R₂ * σ₂ R₂)) * hc + (σ₂ R₂ * σ₂ R₂) * e₁ + e₂)
  refine ⟨σ, hσ, fun p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂ => ?_⟩
  have h5 : (-1 : ℤ) ^ ((m₁ + p₁) * (m₂ + n₂)) =
      (-1) ^ (p₁ * (p₂ + q₂)) * (-1) ^ (m₁ * (m₂ + n₂)) := by
    rw [add_mul, pow_add, mul_comm]
    congr 1
    exact neg_one_pow_congr ((h₂.modEq hR₂ hS₂ j₂ i₂).mul_left p₁)
  rw [hσ.eq_mul_sign (h3 hR₁ hR₂) (h3 hS₁ hS₂) (isInvertible_together j₁ j₂)
    (isInvertible_together i₁ i₂), sign_together j₁ i₁ j₂ i₂ (h₁.sub_mem hR₁ hS₁)
      (h₂.sub_mem hR₂ hS₂), hσ₁.eq_mul_sign hR₁ hS₁ j₁ i₁, hσ₂.eq_mul_sign hR₂ hS₂ j₂ i₂, h4, h5]
  linear_combination (-1) ^ (p₁ * (p₂ + q₂)) * c * σ₁ R₁ * σ₂ R₂ * sign R₁ S₁ * sign R₂ S₂ * e₃

/-- **Signs of the second summands exist** for given signs of the direct sums and of the first
summands. -/
private theorem IsOperatorClass.exists_areSumSigns_second {𝒟₁ : Set (E₁ →L[ℝ] F₁)}
    {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {𝒟 : Set (E₁ × E₂ →L[ℝ] F₁ × F₂)} {σ₁ : BorderFunction E₁ F₁}
    {σ : BorderFunction (E₁ × E₂) (F₁ × F₂)} {c : ℤ} (h𝒟 : IsOperatorClass 𝒟)
    (h₁ : IsOperatorClass 𝒟₁) (h₂ : IsOperatorClass 𝒟₂) (hσ₁ : Orients 𝒟₁ σ₁) (hσ : Orients 𝒟 σ)
    (h : ∀ {T₁ T₂}, T₁ ∈ 𝒟₁ → T₂ ∈ 𝒟₂ → T₁.prodMap T₂ ∈ 𝒟) (hc : c * c = 1) :
    ∃ σ₂, Orients 𝒟₂ σ₂ ∧ AreSumSigns c 𝒟₁ σ₁ 𝒟₂ σ₂ σ := by
  obtain ⟨_, _, S, hS, i⟩ := h₂.exists_isInvertible
  obtain ⟨σ₂, hσ₂, -⟩ := h₂.exists_orients hS i (one_mul 1)
  obtain ⟨σ', hσ', h1⟩ := h𝒟.exists_areSumSigns h₁ h₂ hσ₁ hσ₂ h hc
  obtain ⟨c', hc', h2⟩ := hσ'.exists_isMultiple hσ h𝒟
  refine ⟨⟨fun S => c' * σ₂ S⟩, hσ₂.of_isMultiple (fun _ _ _ _ _ => rfl) hc',
    fun p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂ => ?_⟩
  rw [h2 _ (by rw [corner_together]; exact h hS₁ hS₂) (isInvertible_together i₁ i₂),
    h1 S₁ S₂ hS₁ hS₂ i₁ i₂]
  ring

section Glued

variable {ι : Type*} {l : Filter ι} {P : ι → Pieces E₁ F₁ (E₁ × E₁) (F₁ × F₁)}
  {Q : ι → Pieces E₂ F₂ (E₂ × E₂) (F₂ × F₂)} {𝒟₁ 𝒟₁' 𝒟₁'' : Set (E₁ →L[ℝ] F₁)}
  {𝒟₂ 𝒟₂' 𝒟₂'' : Set (E₂ →L[ℝ] F₂)} {𝒟 𝒟' 𝒟'' : Set (E₁ × E₂ →L[ℝ] F₁ × F₂)}
  {σ₁ σ₁' σ₁'' : BorderFunction E₁ F₁} {σ₂ σ₂' σ₂'' : BorderFunction E₂ F₂}
  {σ σ' σ'' : BorderFunction (E₁ × E₂) (F₁ × F₂)} {c c' c'' : ℤ} {e₁ e₂ : ZMod 2}

variable {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ} {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
  {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)} {S₃ : E₁ × (Fin p₃ → ℝ) →L[ℝ] F₁ × (Fin q₃ → ℝ)}
  {S₄ : E₂ × (Fin p₄ → ℝ) →L[ℝ] F₂ × (Fin q₄ → ℝ)}

/-- The sign of a direct sum which is glued from direct sums is the product of the signs of glued
summands. -/
private theorem IsGlueing.exists_glued_together_eq
    (h : IsGlueing l (fun i => (P i).beside (Q i)) 𝒟 𝒟' 𝒟'') (h₁ : IsGlueing l P 𝒟₁ 𝒟₁' 𝒟₁'')
    (h₂ : IsGlueing l Q 𝒟₂ 𝒟₂' 𝒟₂'') (hσ : Orients 𝒟 σ)
    (h𝒟 : ∀ {T₁ T₂}, T₁ ∈ 𝒟₁ → T₂ ∈ 𝒟₂ → T₁.prodMap T₂ ∈ 𝒟) (hs : AreSumSigns c 𝒟₁ σ₁ 𝒟₂ σ₂ σ)
    (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible) (i₃ : S₃.IsInvertible) (i₄ : S₄.IsInvertible) :
    ∃ ε > 0, ∀ᶠ i in l, ∀ T ∈ 𝒟, ∀ T₁ ∈ 𝒟₁, ∀ T₂ ∈ 𝒟₂, ((P i).beside (Q i)).IsSplit T
      (((corner S₁).prodMap (corner S₂)).prodMap ((corner S₃).prodMap (corner S₄))) ε →
        (P i).IsSplit T₁ ((corner S₁).prodMap (corner S₃)) ε →
          (Q i).IsSplit T₂ ((corner S₂).prodMap (corner S₄)) ε →
            σ (((P i).beside (Q i)).glued T (together (together S₁ S₂) (together S₃ S₄))) =
              (-1) ^ ((p₁ + p₃) * (p₂ + p₄ + (q₂ + q₄))) *
                (c * (σ₁ ((P i).glued T₁ (together S₁ S₃)) *
                  σ₂ ((Q i).glued T₂ (together S₂ S₄)))) * (-1) ^ (p₂ * p₃ + q₂ * q₃) := by
  obtain ⟨ε₀, hε₀, f₀⟩ := exists_sign_beside h.isExhausting i₁ i₂ i₃ i₄
  obtain ⟨ε₃, hε₃, f₃⟩ := h₁.isExhausting.exists_isInvertible_glued (isInvertible_together i₁ i₃)
  obtain ⟨ε₄, hε₄, f₄⟩ := h₂.isExhausting.exists_isInvertible_glued (isInvertible_together i₂ i₄)
  simp only [corner_together] at f₃ f₄
  obtain ⟨ε, hε, k⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ :=
    ⟨min ε₀ (min ε₃ ε₄), by simp [*], by simp⟩
  refine ⟨ε, hε, ?_⟩
  filter_upwards [f₀, f₃, f₄] with i f₀ f₃ f₄ T hT T₁ hT₁ T₂ hT₂ k₀ k₁ k₂
  obtain ⟨j₀, g₀⟩ := f₀ T T₁ T₂ (k₀.mono k.1) ((k₁.beside k₂ hε.le).mono k.1)
    (h.whole.sub_mem (h𝒟 hT₁ hT₂) hT)
  have j₁ := f₃ T₁ (k₁.mono k.2.1)
  have j₂ := f₄ T₂ (k₂.mono k.2.2)
  rw [hσ.eq_mul_sign (by
    rw [corner_together, Pieces.corner_glued, Pieces.corner_glued]
    exact h𝒟 hT₁ hT₂) (by rwa [Pieces.corner_glued]) (isInvertible_together j₁ j₂) j₀, g₀,
    hs _ _ (by rwa [Pieces.corner_glued]) (by rwa [Pieces.corner_glued]) j₁ j₂]

/-- The order of the further unknowns and equations. -/
private theorem neg_one_pow_order (p₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ) :
    (-1 : ℤ) ^ ((p₁ + p₃) * (p₂ + p₄ + (q₂ + q₄))) * (-1) ^ (p₁ * (p₃ + q₃)) *
      (-1) ^ (p₂ * (p₄ + q₄)) * (-1) ^ (p₂ * p₃ + q₂ * q₃) =
        (-1) ^ ((p₂ + q₂) * (p₃ + q₃)) * ((-1) ^ ((p₁ + p₂) * (p₃ + p₄ + (q₃ + q₄))) *
          (-1) ^ (p₁ * (p₂ + q₂)) * (-1) ^ (p₃ * (p₄ + q₄))) := by
  simp only [← pow_add]
  have h3 : (p₁ + p₃) * (p₂ + p₄ + (q₂ + q₄)) + p₁ * (p₃ + q₃) + p₂ * (p₄ + q₄) +
      (p₂ * p₃ + q₂ * q₃) + 2 * ((p₁ + p₂) * (p₃ + p₄ + (q₃ + q₄)) + p₁ * (p₂ + q₂) +
        p₃ * (p₄ + q₄)) = (p₂ + q₂) * (p₃ + q₃) + ((p₁ + p₂) * (p₃ + p₄ + (q₃ + q₄)) +
          p₁ * (p₂ + q₂) + p₃ * (p₄ + q₄)) + 2 * (p₁ * (p₂ + p₃ + p₄ + q₂ + q₃ + q₄) +
            p₂ * (p₃ + p₄ + q₄) + p₃ * (p₄ + q₄)) := by ring
  exact neg_one_pow_congr ((Nat.add_mul_mod_self_left _ _ _).symm.trans
    ((congrArg (· % 2) h3).trans (Nat.add_mul_mod_self_left _ _ _)))

/-- **The signs of direct sums multiply** when operators are glued. -/
theorem IsGlueing.multiplies_of_areSumSigns
    (h : IsGlueing l (fun i => (P i).beside (Q i)) 𝒟 𝒟' 𝒟'') (h₁ : IsGlueing l P 𝒟₁ 𝒟₁' 𝒟₁'')
    (h₂ : IsGlueing l Q 𝒟₂ 𝒟₂' 𝒟₂'') (hσ : Orients 𝒟 σ) (hσ' : Orients 𝒟' σ')
    (hσ'' : Orients 𝒟'' σ'') (hm₁ : Multiplies l P 1 𝒟₁ σ₁ 𝒟₁' σ₁' 𝒟₁'' σ₁'')
    (hm₂ : Multiplies l Q 1 𝒟₂ σ₂ 𝒟₂' σ₂' 𝒟₂'' σ₂'')
    (h𝒟 : ∀ {T₁ T₂}, T₁ ∈ 𝒟₁ → T₂ ∈ 𝒟₂ → T₁.prodMap T₂ ∈ 𝒟)
    (h𝒟' : ∀ {T₁ T₂}, T₁ ∈ 𝒟₁' → T₂ ∈ 𝒟₂' → T₁.prodMap T₂ ∈ 𝒟')
    (h𝒟'' : ∀ {T₁ T₂}, T₁ ∈ 𝒟₁'' → T₂ ∈ 𝒟₂'' → T₁.prodMap T₂ ∈ 𝒟'')
    (hs : AreSumSigns c 𝒟₁ σ₁ 𝒟₂ σ₂ σ) (hs' : AreSumSigns c' 𝒟₁' σ₁' 𝒟₂' σ₂' σ')
    (hs'' : AreSumSigns c'' 𝒟₁'' σ₁'' 𝒟₂'' σ₂'' σ'') (hc' : c' * c' = 1) (hc'' : c'' * c'' = 1)
    (he₁ : HasParity 𝒟₁'' e₁) (he₂ : HasParity 𝒟₂' e₂) :
    Multiplies l (fun i => (P i).beside (Q i)) ((-1) ^ (e₂ * e₁).val * (c * (c' * c''))) 𝒟 σ 𝒟' σ'
      𝒟'' σ'' := by
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := h₁.first.exists_isInvertible
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := h₂.first.exists_isInvertible
  obtain ⟨p₃, q₃, S₃, hS₃, i₃⟩ := h₁.second.exists_isInvertible
  obtain ⟨p₄, q₄, S₄, hS₄, i₄⟩ := h₂.second.exists_isInvertible
  refine h.multiplies_of_pair hσ hσ' hσ'' (by rw [corner_together]; exact h𝒟' hS₁ hS₂)
    (by rw [corner_together]; exact h𝒟'' hS₃ hS₄) (isInvertible_together i₁ i₂)
    (isInvertible_together i₃ i₄) ?_
  obtain ⟨ε₀, hε₀, f₀⟩ := h.exists_glued_together_eq h₁ h₂ hσ h𝒟 hs i₁ i₂ i₃ i₄
  obtain ⟨ε₁, hε₁, f₁⟩ := hm₁ S₁ S₃ hS₁ hS₃ i₁ i₃
  obtain ⟨ε₂, hε₂, f₂⟩ := hm₂ S₂ S₄ hS₂ hS₄ i₂ i₄
  obtain ⟨ε, hε, k⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ :=
    ⟨min ε₀ (min ε₁ ε₂), by simp [*], by simp⟩
  refine ⟨ε₀, hε₀, ?_⟩
  simp only [corner_together]
  filter_upwards [f₀, f₁, f₂, h₁.exists_isSplit hS₁ hS₃ hε, h₂.exists_isSplit hS₂ hS₄ hε]
    with i f₀ f₁ f₂ ⟨T₁, hT₁, k₁⟩ ⟨T₂, hT₂, k₂⟩ T hT hTs
  rw [f₀ T hT T₁ hT₁ T₂ hT₂ hTs (k₁.mono k.1) (k₂.mono k.1), f₁ T₁ hT₁ (k₁.mono k.2.1),
    f₂ T₂ hT₂ (k₂.mono k.2.2), hs' S₁ S₂ hS₁ hS₂ i₁ i₂, hs'' S₃ S₄ hS₃ hS₄ i₃ i₄]
  have h3 := neg_one_pow_order p₁ p₂ q₂ p₃ q₃ p₄ q₄
  rw [← he₂ hS₂ i₂, ← he₁ hS₃ i₃, ← Nat.cast_mul, neg_one_pow_val]
  generalize (-1 : ℤ) ^ ((p₁ + p₂) * (p₃ + p₄ + (q₃ + q₄))) = a₁ at *
  generalize (-1 : ℤ) ^ (p₁ * (p₂ + q₂)) = a₂ at *
  generalize (-1 : ℤ) ^ (p₃ * (p₄ + q₄)) = a₃ at *
  generalize (-1 : ℤ) ^ ((p₁ + p₃) * (p₂ + p₄ + (q₂ + q₄))) = b₁ at *
  generalize (-1 : ℤ) ^ (p₁ * (p₃ + q₃)) = b₂ at *
  generalize (-1 : ℤ) ^ (p₂ * (p₄ + q₄)) = b₃ at *
  generalize (-1 : ℤ) ^ (p₂ * p₃ + q₂ * q₃) = b₄ at *
  generalize (-1 : ℤ) ^ ((p₂ + q₂) * (p₃ + q₃)) = n at *
  linear_combination c * σ₁' S₁ * σ₁'' S₃ * σ₂' S₂ * σ₂'' S₄ * h3 - n * (a₁ * a₂ * a₃) * c *
    σ₁' S₁ * σ₁'' S₃ * σ₂' S₂ * σ₂'' S₄ * (c'' * c'' * hc' + hc'')

/-- **The signs of the second summands multiply** if those of the direct sums and of the first
summands do. -/
theorem IsGlueing.multiplies_second
    (h : IsGlueing l (fun i => (P i).beside (Q i)) 𝒟 𝒟' 𝒟'') (h₁ : IsGlueing l P 𝒟₁ 𝒟₁' 𝒟₁'')
    (h₂ : IsGlueing l Q 𝒟₂ 𝒟₂' 𝒟₂'') (hσ : Orients 𝒟 σ) (hσ₁' : Orients 𝒟₁' σ₁')
    (hσ₁'' : Orients 𝒟₁'' σ₁'') (hσ₂ : Orients 𝒟₂ σ₂) (hσ₂' : Orients 𝒟₂' σ₂')
    (hσ₂'' : Orients 𝒟₂'' σ₂'')
    (hm : Multiplies l (fun i => (P i).beside (Q i)) 1 𝒟 σ 𝒟' σ' 𝒟'' σ'')
    (hm₁ : Multiplies l P 1 𝒟₁ σ₁ 𝒟₁' σ₁' 𝒟₁'' σ₁'')
    (h𝒟 : ∀ {T₁ T₂}, T₁ ∈ 𝒟₁ → T₂ ∈ 𝒟₂ → T₁.prodMap T₂ ∈ 𝒟)
    (h𝒟' : ∀ {T₁ T₂}, T₁ ∈ 𝒟₁' → T₂ ∈ 𝒟₂' → T₁.prodMap T₂ ∈ 𝒟')
    (h𝒟'' : ∀ {T₁ T₂}, T₁ ∈ 𝒟₁'' → T₂ ∈ 𝒟₂'' → T₁.prodMap T₂ ∈ 𝒟'')
    (hs : AreSumSigns c 𝒟₁ σ₁ 𝒟₂ σ₂ σ) (hs' : AreSumSigns c' 𝒟₁' σ₁' 𝒟₂' σ₂' σ')
    (hs'' : AreSumSigns c'' 𝒟₁'' σ₁'' 𝒟₂'' σ₂'' σ'') (hc : c * c = 1) (he₁ : HasParity 𝒟₁'' e₁)
    (he₂ : HasParity 𝒟₂' e₂) :
    Multiplies l Q ((-1) ^ (e₂ * e₁).val * (c * (c' * c''))) 𝒟₂ σ₂ 𝒟₂' σ₂' 𝒟₂'' σ₂'' := by
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := h₁.first.exists_isInvertible
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := h₂.first.exists_isInvertible
  obtain ⟨p₃, q₃, S₃, hS₃, i₃⟩ := h₁.second.exists_isInvertible
  obtain ⟨p₄, q₄, S₄, hS₄, i₄⟩ := h₂.second.exists_isInvertible
  refine h₂.multiplies_of_pair hσ₂ hσ₂' hσ₂'' hS₂ hS₄ i₂ i₄ ?_
  obtain ⟨ε₀, hε₀, f₀⟩ := h.exists_glued_together_eq h₁ h₂ hσ h𝒟 hs i₁ i₂ i₃ i₄
  obtain ⟨ε₁, hε₁, f₁⟩ := hm₁ S₁ S₃ hS₁ hS₃ i₁ i₃
  obtain ⟨ε₂, hε₂, f₂⟩ := hm (together S₁ S₂) (together S₃ S₄)
    (by rw [corner_together]; exact h𝒟' hS₁ hS₂) (by rw [corner_together]; exact h𝒟'' hS₃ hS₄)
    (isInvertible_together i₁ i₂) (isInvertible_together i₃ i₄)
  simp only [corner_together] at f₂
  obtain ⟨ε, hε, k⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ :=
    ⟨min ε₀ (min ε₁ ε₂), by simp [*], by simp⟩
  refine ⟨ε, hε, ?_⟩
  filter_upwards [f₀, f₁, f₂, h₁.exists_isSplit hS₁ hS₃ hε] with i f₀ f₁ f₂ ⟨T₁, hT₁, k₁⟩ T₂ hT₂ k₂
  have k₃ := k₁.beside k₂ hε.le
  have h4 := f₂ _ (h𝒟 hT₁ hT₂) (k₃.mono k.2.2)
  rw [f₀ _ (h𝒟 hT₁ hT₂) T₁ hT₁ T₂ hT₂ (k₃.mono k.1) (k₁.mono k.1) (k₂.mono k.1),
    f₁ T₁ hT₁ (k₁.mono k.2.1), hs' S₁ S₂ hS₁ hS₂ i₁ i₂, hs'' S₃ S₄ hS₃ hS₄ i₃ i₄] at h4
  have h3 := neg_one_pow_order p₁ p₂ q₂ p₃ q₃ p₄ q₄
  have hn := neg_one_pow_mul_self ((p₂ + q₂) * (p₃ + q₃))
  have h5 : (-1 : ℤ) ^ ((p₁ + p₃) * (p₂ + p₄ + (q₂ + q₄))) * (-1) ^ (p₁ * (p₃ + q₃)) *
      (-1) ^ (p₂ * p₃ + q₂ * q₃) * (c * (σ₁' S₁ * σ₁'' S₃)) ≠ 0 := by
    refine mul_ne_zero (by simp) (mul_ne_zero ?_ (mul_ne_zero ?_ ?_))
    · exact left_ne_zero_of_mul_eq_one hc
    · exact left_ne_zero_of_mul_eq_one (hσ₁'.mul_self hS₁ i₁)
    · exact left_ne_zero_of_mul_eq_one (hσ₁''.mul_self hS₃ i₃)
  refine mul_left_cancel₀ h5 ?_
  clear h5
  rw [← he₂ hS₂ i₂, ← he₁ hS₃ i₃, ← Nat.cast_mul, neg_one_pow_val]
  generalize (-1 : ℤ) ^ ((p₁ + p₂) * (p₃ + p₄ + (q₃ + q₄))) = a₁ at *
  generalize (-1 : ℤ) ^ (p₁ * (p₂ + q₂)) = a₂ at *
  generalize (-1 : ℤ) ^ (p₃ * (p₄ + q₄)) = a₃ at *
  generalize (-1 : ℤ) ^ ((p₁ + p₃) * (p₂ + p₄ + (q₂ + q₄))) = b₁ at *
  generalize (-1 : ℤ) ^ (p₁ * (p₃ + q₃)) = b₂ at *
  generalize (-1 : ℤ) ^ (p₂ * (p₄ + q₄)) = b₃ at *
  generalize (-1 : ℤ) ^ (p₂ * p₃ + q₂ * q₃) = b₄ at *
  generalize (-1 : ℤ) ^ ((p₂ + q₂) * (p₃ + q₃)) = n at *
  linear_combination h4 - c' * c'' * (σ₁' S₁ * σ₂' S₂ * σ₁'' S₃ * σ₂'' S₄) * (n * c ^ 2 * h3 +
    a₁ * a₂ * a₃ * (n * n * hc + hn))

end Glued

private theorem neg_one_pow_degrees (a b c d : ZMod 2) : (-1 : ℤ) ^ ((a + b) * d).val *
    ((-1) ^ (a * (c + d)).val * ((-1) ^ (a * c).val * (-1) ^ (b * d).val)) = 1 := by
  revert a b c d
  decide

namespace IsSignedLine

variable {ι 𝓛 : Type*} {l : Filter ι} [l.NeBot] {Y₁ : ι → ι → Pieces E₁ F₁ (E₁ × E₁) (F₁ × F₁)}
  {Y₂ : ι → ι → Pieces E₂ F₂ (E₂ × E₂) (F₂ × F₂)} {𝒟₁ : 𝓛 → 𝓛 → Set (E₁ →L[ℝ] F₁)}
  {𝒟₂ : 𝓛 → 𝓛 → Set (E₂ →L[ℝ] F₂)} {𝒟 : 𝓛 → 𝓛 → Set (E₁ × E₂ →L[ℝ] F₁ × F₂)}
  {σ₁ : 𝓛 → 𝓛 → BorderFunction E₁ F₁} {σ₂ : 𝓛 → 𝓛 → BorderFunction E₂ F₂} {e : 𝓛 → 𝓛 → ZMod 2}
  {d : 𝓛 → ZMod 2}

/-- **Coherent signs of direct sums exist.**  The second summands have the degrees `d`, and the
first ones have the parities `e`. -/
theorem exists_beside (hσ₁ : IsSignedLine l Y₁ 𝒟₁ σ₁) (hσ₂ : IsSignedLine l Y₂ 𝒟₂ σ₂)
    (hg : ∀ r s t, ∀ᶠ i in l,
      IsGlueing l (fun j => (Y₁ i j).beside (Y₂ i j)) (𝒟 r t) (𝒟 r s) (𝒟 s t))
    (h : ∀ {s t T₁ T₂}, T₁ ∈ 𝒟₁ s t → T₂ ∈ 𝒟₂ s t → T₁.prodMap T₂ ∈ 𝒟 s t)
    (he : ∀ s t, HasParity (𝒟₁ s t) (e s t)) (hd : ∀ s t, HasParity (𝒟₂ s t) (d s + d t)) :
    ∃ σ, IsSignedLine l (fun i j => (Y₁ i j).beside (Y₂ i j)) 𝒟 σ ∧
      ∀ s t, AreSumSigns ((-1) ^ (d s * e s t).val) (𝒟₁ s t) (σ₁ s t) (𝒟₂ s t) (σ₂ s t)
        (σ s t) := by
  choose σ hσ hσ' using fun s t => (hg s s t).exists.choose_spec.second.exists_areSumSigns
    (hσ₁.isOperatorClass s t) (hσ₂.isOperatorClass s t) (hσ₁.orients s t) (hσ₂.orients s t) h
    (neg_one_pow_mul_self (d s * e s t).val)
  refine ⟨σ, ⟨hg, hσ, fun r s t => ?_⟩, hσ'⟩
  filter_upwards [hg r s t, hσ₁.isGlueing r s t, hσ₂.isGlueing r s t, hσ₁.multiplies r s t,
    hσ₂.multiplies r s t] with i g g₁ g₂ m₁ m₂
  have h1 := g.multiplies_of_areSumSigns g₁ g₂ (hσ r t) (hσ r s) (hσ s t) m₁ m₂ h h h (hσ' r t)
    (hσ' r s) (hσ' s t) (neg_one_pow_mul_self _) (neg_one_pow_mul_self _) (he s t) (hd r s)
  convert h1 using 1
  rw [(he r t).unique (g₁.hasParity (he r s) (he s t)) (hσ₁.isOperatorClass r t),
    neg_one_pow_degrees]

/-- **Coherent signs of the second summands exist**, if the direct sums and the first summands have
coherent signs. -/
theorem exists_second {σ : 𝓛 → 𝓛 → BorderFunction (E₁ × E₂) (F₁ × F₂)}
    (hσ : IsSignedLine l (fun i j => (Y₁ i j).beside (Y₂ i j)) 𝒟 σ)
    (hσ₁ : IsSignedLine l Y₁ 𝒟₁ σ₁)
    (hg : ∀ r s t, ∀ᶠ i in l, IsGlueing l (Y₂ i) (𝒟₂ r t) (𝒟₂ r s) (𝒟₂ s t))
    (h : ∀ {s t T₁ T₂}, T₁ ∈ 𝒟₁ s t → T₂ ∈ 𝒟₂ s t → T₁.prodMap T₂ ∈ 𝒟 s t)
    (he : ∀ s t, HasParity (𝒟₁ s t) (e s t)) (hd : ∀ s t, HasParity (𝒟₂ s t) (d s + d t)) :
    ∃ σ₂, IsSignedLine l Y₂ 𝒟₂ σ₂ ∧
      ∀ s t, AreSumSigns ((-1) ^ (d s * e s t).val) (𝒟₁ s t) (σ₁ s t) (𝒟₂ s t) (σ₂ s t)
        (σ s t) := by
  choose σ₂ hσ₂ hσ₂' using fun s t => (hσ.isOperatorClass s t).exists_areSumSigns_second
    (hσ₁.isOperatorClass s t) (hg s s t).exists.choose_spec.second (hσ₁.orients s t)
      (hσ.orients s t) h (neg_one_pow_mul_self (d s * e s t).val)
  refine ⟨σ₂, ⟨hg, hσ₂, fun r s t => ?_⟩, hσ₂'⟩
  filter_upwards [hσ.isGlueing r s t, hσ₁.isGlueing r s t, hg r s t, hσ.multiplies r s t,
    hσ₁.multiplies r s t] with i g g₁ g₂ m m₁
  have h1 := g.multiplies_second g₁ g₂ (hσ.orients r t) (hσ₁.orients r s) (hσ₁.orients s t)
    (hσ₂ r t) (hσ₂ r s) (hσ₂ s t) m m₁ h h h (hσ₂' r t) (hσ₂' r s) (hσ₂' s t)
      (neg_one_pow_mul_self _) (he s t) (hd r s)
  convert h1 using 1
  rw [(he r t).unique (g₁.hasParity (he r s) (he s t)) (hσ₁.isOperatorClass r t),
    neg_one_pow_degrees]

end IsSignedLine

end FurtherProofs.InstantonKnot
