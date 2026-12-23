/-
Isomorphisms carry the signs of sums of real and of complex operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedMoving
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Sums

/-!
# Isomorphisms and signs of sums

The linearised Seiberg-Witten equations are the sum of an operator on forms and of a complex linear
one on spinors, up to terms of order zero.  An isomorphism of spin-c structures acts on both parts
and is complex linear on the spinors.  So it changes the signs of the sums as those of the forms.

## Main result

* `FurtherProofs.InstantonKnot.IsSum.eq_of_isMultiple`: **the sign of an isomorphism**.
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E₁ F₁ E₂ F₂ G₁ H₁ G₂ H₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [CompleteSpace G₂] [NormedAddCommGroup H₂]
  [NormedSpace ℝ H₂] [CompleteSpace H₂] {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Set (E₂ →L[ℝ] F₂)}
  {σ₁ : BorderFunction E₁ F₁} {J : E₂ →L[ℝ] E₂} {J' : F₂ →L[ℝ] F₂}

/-- **The sign of a sum** with any almost complex linear operator. -/
private theorem IsSum.together_eq_of_mem {𝒟 : Set (E₁ × E₂ →L[ℝ] F₁ × F₂)}
    {σ : BorderFunction (E₁ × E₂) (F₁ × F₂)} (h : IsSum 𝒟₁ σ₁ 𝒟₂ (complexSigns J J') 𝒟 σ)
    (h𝒟 : IsOperatorClass 𝒟) (h₂ : IsOperatorClass 𝒟₂) (hJ : J ∘L J = -.id ℝ E₂)
    (hJ' : J' ∘L J' = -.id ℝ F₂) (hc : ∀ T ∈ 𝒟₂, IsAlmostComplex J J' T) {p₁ q₁ p₂ q₂ : ℕ}
    {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
    {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)} (hS₁ : corner S₁ ∈ 𝒟₁)
    (hS : (corner S₁).prodMap (corner S₂) ∈ 𝒟) (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible) :
    σ (together S₁ S₂) = σ₁ S₁ * complexSigns J J' S₂ := by
  obtain ⟨p, q, S₀, hS₀, i₀⟩ := h₂.exists_isInvertible
  have h1 : corner S₂ - corner S₀ ∈ approximable E₂ F₂ := by
    refine (congrArg (· ∈ approximable E₂ F₂) (ContinuousLinearMap.ext fun u => ?_)).mp
      (comp_mem_approximable (.snd ℝ F₁ F₂) (mem_approximable_comp
        (h𝒟.sub_mem (h.prodMap_mem hS₁ hS₀) hS) (.inr ℝ E₁ E₂)))
    rfl
  have h2 : IsOperatorClass {T : E₂ →L[ℝ] F₂ | T - corner S₀ ∈ approximable E₂ F₂} :=
    ⟨fun {T T'} hT hT' => sub_sub_sub_cancel_right T' T (corner S₀) ▸ sub_mem hT' hT, p, q, S₀,
      by simp, i₀⟩
  have h3 := h2.orients_complexSigns hJ hJ' fun T hT => (hc _ hS₀).of_sub_mem hT
  have h4 : corner (E := E₁ × E₂) (F := F₁ × F₂) (together S₁ S₂) ∈ 𝒟 := by rwa [corner_together]
  rw [h.orients.eq_mul_sign (h.corner_mem hS₁ hS₀) h4 (isInvertible_together i₁ i₀)
    (isInvertible_together i₁ i₂),
    h.together_eq hS₁ hS₀ i₁ i₀, sign_together_left i₁ i₀ i₂ h1, mul_assoc,
    h3.eq_mul_sign (S := S₀) (by simp) h1 i₀ i₂]

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {a : E ≃L[ℝ] G} {b : F ≃L[ℝ] H} {a₁ : E₁ ≃L[ℝ] G₁} {b₁ : F₁ ≃L[ℝ] H₁}
  {a₂ : E₂ ≃L[ℝ] G₂} {b₂ : F₂ ≃L[ℝ] H₂} {p : E ≃L[ℝ] E₁ × E₂} {q : F ≃L[ℝ] F₁ × F₂}
  {p' : G ≃L[ℝ] G₁ × G₂} {q' : H ≃L[ℝ] H₁ × H₂} {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F}
  {𝒟' : Set (G →L[ℝ] H)} {σ' : BorderFunction G H} {𝒟₁' : Set (G₁ →L[ℝ] H₁)}
  {σ₁' : BorderFunction G₁ H₁} {𝒟₂' : Set (G₂ →L[ℝ] H₂)} {K : G₂ →L[ℝ] G₂} {K' : H₂ →L[ℝ] H₂}
  {c ε : ℤ}

/-- **The sign of an isomorphism** which acts on both parts and is complex linear on the second. -/
theorem IsSum.eq_of_isMultiple
    (h : IsSum 𝒟₁ σ₁ 𝒟₂ (complexSigns J J') (carriedClass p q 𝒟) (σ.carried p q))
    (h' : IsSum 𝒟₁' σ₁' 𝒟₂' (complexSigns K K') (carriedClass p' q' 𝒟') (σ'.carried p' q'))
    (h₁ : IsOperatorClass 𝒟₁) (h₂ : IsOperatorClass 𝒟₂) (h𝒟' : IsOperatorClass 𝒟')
    (h₂' : IsOperatorClass 𝒟₂') (hσ₁ : Orients 𝒟₁ σ₁) (hJ : J ∘L J = -.id ℝ E₂)
    (hJ' : J' ∘L J' = -.id ℝ F₂) (hK : K ∘L K = -.id ℝ G₂) (hK' : K' ∘L K' = -.id ℝ H₂)
    (hc : ∀ T ∈ 𝒟₂, IsAlmostComplex J J' T) (hc' : ∀ T ∈ 𝒟₂', IsAlmostComplex K K' T)
    (ha : ∀ u, p' (a u) = (a₁ (p u).1, a₂ (p u).2)) (hb : ∀ f, q' (b f) = (b₁ (q f).1, b₂ (q f).2))
    (ha₂ : ∀ u, a₂ (J u) = K (a₂ u)) (hb₂ : ∀ f, b₂ (J' f) = K' (b₂ f))
    (m : ∀ T ∈ 𝒟, b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap ∈ 𝒟')
    (m₁ : ∀ T ∈ 𝒟₁, b₁.toContinuousLinearMap ∘L T ∘L a₁.symm.toContinuousLinearMap ∈ 𝒟₁')
    (e : IsMultiple c 𝒟 σ (σ'.carried a.symm b.symm))
    (e₁ : IsMultiple ε 𝒟₁ σ₁ (σ₁'.carried a₁.symm b₁.symm)) : c = ε := by
  obtain ⟨k, l, S₁, hS₁, i₁⟩ := h₁.exists_isInvertible
  obtain ⟨k', l', S₂, hS₂, i₂⟩ := h₂.exists_isInvertible
  have h3 := h.together_eq hS₁ hS₂ i₁ i₂
  have h5 := corner_carried_symm_mem (h.corner_mem hS₁ hS₂)
  have h6 := e (carried p.symm q.symm (together S₁ S₂)) h5
    (isInvertible_carried (isInvertible_together i₁ i₂))
  have h7 : carried a b (carried p.symm q.symm (together S₁ S₂)) =
      carried p'.symm q'.symm (together (carried a₁ b₁ S₁) (carried a₂ b₂ S₂)) := by
    rw [carried_together]
    refine ContinuousLinearMap.ext fun x => ?_
    have h7 (y : G) : p (a.symm y) = (a₁.symm (p' y).1, a₂.symm (p' y).2) := by
      have h8 := ha (a.symm y)
      rw [a.apply_symm_apply] at h8
      rw [h8, a₁.symm_apply_apply, a₂.symm_apply_apply]
    have h9 (y : F₁ × F₂) : b (q.symm y) = q'.symm (b₁ y.1, b₂ y.2) := by
      rw [q'.eq_symm_apply, hb, q.apply_symm_apply]
    have h10 := congrArg (fun v => together S₁ S₂ (v, x.2)) (h7 x.1)
    exact Prod.ext ((h9 _).trans (congrArg (fun v => q'.symm (b₁.prodCongr b₂ v.1)) h10))
      (congrArg (·.2) h10)
  have h8 := m _ h5
  rw [← corner_carried, h7, corner_carried, corner_together] at h8
  have h9 := h'.together_eq_of_mem h𝒟'.carried h₂' hK hK' hc' (S₁ := carried a₁ b₁ S₁)
    (S₂ := carried a₂ b₂ S₂) (by rw [corner_carried]; exact m₁ _ hS₁) h8 (isInvertible_carried i₁)
      (isInvertible_carried i₂)
  have h10 := isMultiple_complexSigns hJ hJ' ha₂ hb₂ hc S₂ hS₂ i₂
  have h11 : c * (σ₁ S₁ * complexSigns J J' S₂) = ε * σ₁ S₁ * (1 * complexSigns J J' S₂) :=
    (congrArg (c * ·) h3.symm).trans (h6.symm.trans ((congrArg (fun S => σ' S) h7).trans
      (h9.trans (congrArg₂ (· * ·) (e₁ S₁ hS₁ i₁) h10))))
  linear_combination σ₁ S₁ * complexSigns J J' S₂ * h11 - (c - ε) * (complexSigns J J' S₂ *
    complexSigns J J' S₂ * hσ₁.mul_self hS₁ i₁ +
      (h₂.orients_complexSigns hJ hJ' hc).mul_self hS₂ i₂)

end FurtherProofs.InstantonKnot
