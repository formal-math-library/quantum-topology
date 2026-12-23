/-
Coherent signs of direct sums over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedMoving.Glueing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SumSigns

/-!
# Coherent signs of direct sums over a cylinder

The operators over a cylinder may be direct sums of operators on forms and of complex linear ones on
spinors.  Let their limits on forms be complex linear as well, but for complex structures which may
depend on the limit.  If coherent signs are the complex signs for each of these structures, then
they are products of signs on forms and of the complex signs on spinors.

## Main result

* `FurtherProofs.InstantonKnot.exists_isSum_of_complexSigns`
-/

open Filter

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {ι P Q : Type*} {l : Filter ι} [l.NeBot] {E F E₁ F₁ E₂ F₂ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [CompleteSpace F₂] {a : E ≃L[ℝ] E₁ × E₂} {b : F ≃L[ℝ] F₁ × F₂}
  {Y : ι → ι → Pieces E F (E × E) (F × F)} {Y₁ : ι → ι → Pieces E₁ F₁ (E₁ × E₁) (F₁ × F₁)}
  {Y₂ : ι → ι → Pieces E₂ F₂ (E₂ × E₂) (F₂ × F₂)} {𝒟 : P × Q → P × Q → Set (E →L[ℝ] F)}
  {𝒟₁ : P → P → Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Q → Q → Set (E₂ →L[ℝ] F₂)}
  {σ : P × Q → P × Q → BorderFunction E F} {σ₁ : P → P → BorderFunction E₁ F₁}
  {J : P → E →L[ℝ] E} {K : P → F →L[ℝ] F} {J₁ : P → E₁ →L[ℝ] E₁} {K₁ : P → F₁ →L[ℝ] F₁}
  {J₂ : E₂ →L[ℝ] E₂} {K₂ : F₂ →L[ℝ] F₂}

/-- **Coherent signs of direct sums** over a cylinder which are the complex signs at all limits are
products of signs on the first summand and of the complex signs on the second one. -/
theorem exists_isSum_of_complexSigns
    (h : ∀ r s t, ∀ᶠ i in l, IsGlueing l (Y i) (𝒟 r t) (𝒟 r s) (𝒟 s t))
    (h₁ : ∀ r s t, ∀ᶠ i in l, IsGlueing l (Y₁ i) (𝒟₁ r t) (𝒟₁ r s) (𝒟₁ s t))
    (h₂ : ∀ r s t, ∀ᶠ i in l, IsGlueing l (Y₂ i) (𝒟₂ r t) (𝒟₂ r s) (𝒟₂ s t))
    (hσ : ∀ s t, Orients (𝒟 s t) (σ s t)) (hσ₁ : ∀ s t, Orients (𝒟₁ s t) (σ₁ s t))
    (m : ∀ r s t, ∀ᶠ i in l, Multiplies l (Y i) 1 (𝒟 r t) (σ r t) (𝒟 r s) (σ r s) (𝒟 s t) (σ s t))
    (m₁ : ∀ r s t, ∀ᶠ i in l,
      Multiplies l (Y₁ i) 1 (𝒟₁ r t) (σ₁ r t) (𝒟₁ r s) (σ₁ r s) (𝒟₁ s t) (σ₁ s t))
    (hY : ∀ᶠ i in l, ∀ᶠ j in l,
      (Y i j).IsCarried ((Y₁ i j).beside (Y₂ i j)) a b (a.prodCongr a) (b.prodCongr b))
    (hY₂ : ∀ᶠ i in l, ∀ᶠ j in l, (Y₂ i j).IsComplex J₂ K₂ (J₂.prodMap J₂) (K₂.prodMap K₂))
    (hJ₁ : ∀ p, J₁ p ∘L J₁ p = -.id ℝ E₁) (hK₁ : ∀ p, K₁ p ∘L K₁ p = -.id ℝ F₁)
    (hJ₂ : J₂ ∘L J₂ = -.id ℝ E₂) (hK₂ : K₂ ∘L K₂ = -.id ℝ F₂)
    (ha : ∀ p u, a (J p u) = (J₁ p).prodMap J₂ (a u))
    (hb : ∀ p v, b (K p v) = (K₁ p).prodMap K₂ (b v))
    (c₁ : ∀ p, ∀ T ∈ 𝒟₁ p p, IsAlmostComplex (J₁ p) (K₁ p) T)
    (c₂ : ∀ s t, ∀ T ∈ 𝒟₂ s t, IsAlmostComplex J₂ K₂ T)
    (h𝒟 : ∀ p q s t {T₁ T₂}, T₁ ∈ 𝒟₁ p q → T₂ ∈ 𝒟₂ s t →
      T₁.prodMap T₂ ∈ carriedClass a b (𝒟 (p, s) (q, t)))
    (e : ∀ p s t, IsMultiple 1 (𝒟 (p, s) (p, t)) (σ (p, s) (p, t)) (complexSigns (J p) (K p)))
    (e₁ : ∀ p, IsMultiple 1 (𝒟₁ p p) (σ₁ p p) (complexSigns (J₁ p) (K₁ p))) :
    ∃ σ' : P → P → BorderFunction E₁ F₁, (∀ p q, Orients (𝒟₁ p q) (σ' p q)) ∧
      ∀ p q s t, IsSum (𝒟₁ p q) (σ' p q) (𝒟₂ s t) (complexSigns J₂ K₂)
        (carriedClass a b (𝒟 (p, s) (q, t))) ((σ (p, s) (q, t)).carried a b) := by
  rcases isEmpty_or_nonempty Q with _ | ⟨⟨q₀⟩⟩
  · exact ⟨σ₁, hσ₁, fun _ _ => isEmptyElim⟩
  have k (s t) : IsOperatorClass (𝒟 s t) := (h s s t).exists.choose_spec.second
  have k₁ (s t) : IsOperatorClass (𝒟₁ s t) := (h₁ s s t).exists.choose_spec.second
  have k₂ (s t) : IsOperatorClass (𝒟₂ s t) := (h₂ s s t).exists.choose_spec.second
  choose τ hτ using fun s t : P × Q => (k s t).carried.exists_isSum (k₁ s.1 t.1) (k₂ s.2 t.2)
    (hσ₁ s.1 t.1) ((k₂ s.2 t.2).orients_complexSigns hJ₂ hK₂ (c₂ s.2 t.2))
    (h𝒟 s.1 t.1 s.2 t.2) (hasParity_of_isAlmostComplex hJ₂ hK₂ (c₂ s.2 t.2))
  have g (r s t) : ∀ᶠ i in l, IsGlueing l (fun j => (Y₁ i j).beside (Y₂ i j))
      (carriedClass a b (𝒟 r t)) (carriedClass a b (𝒟 r s)) (carriedClass a b (𝒟 s t)) := by
    filter_upwards [h r s t, h₁ r.1 s.1 t.1, h₂ r.2 s.2 t.2, hY] with i g g₁ g₂ hi
    exact g.carried (g₁.isExhausting.beside g₂.isExhausting) hi
  obtain ⟨μ, hμ, h3⟩ := exists_isMultiple_mul (σ := fun s t => (σ s t).carried a b) (τ := τ) g
    (fun s t => (hσ s t).carried (k s t)) (fun s t => (hτ s t).orients)
    (fun r s t => by
      filter_upwards [m r s t, hY] with i hi hi' using hi.carried hi')
    fun r s t => by
      filter_upwards [g r s t, h₁ r.1 s.1 t.1, h₂ r.2 s.2 t.2, m₁ r.1 s.1 t.1, hY₂]
        with i g g₁ g₂ m₁ hi
      exact g.multiplies_beside g₁ g₂ (hτ r t) (hτ r s) (hτ s t) m₁
        (g₂.isExhausting.exists_complexSigns_eq hi (fun _ => hJ₂) (fun _ => hK₂) hJ₂ hK₂ hJ₂ hK₂
          (fun _ => c₂ _ _) (c₂ _ _) (c₂ _ _))
        (hasParity_of_isAlmostComplex hJ₂ hK₂ (c₂ _ _))
        (hasParity_of_isAlmostComplex hJ₂ hK₂ (c₂ _ _))
  have h4 (p s t) : μ (p, s) * μ (p, t) = 1 := by
    obtain ⟨_, _, S₁, hS₁, i₁⟩ := (k₁ p p).exists_isInvertible
    obtain ⟨_, _, S₂, hS₂, i₂⟩ := (k₂ s t).exists_isInvertible
    have h5 := isSum_complexSigns (hJ₁ p) (hK₁ p) hJ₂ hK₂ (ha p) (hb p) (c₁ p) (c₂ s t) (k _ _)
      (hσ _ _) (e p s t) (h𝒟 p p s t)
    have h6 := h5.together_eq hS₁ hS₂ i₁ i₂
    have h7 := (hτ (p, s) (p, t)).together_eq hS₁ hS₂ i₁ i₂
    have h8 := h3 (p, s) (p, t) (together S₁ S₂) (h5.corner_mem hS₁ hS₂)
      (isInvertible_together i₁ i₂)
    have h9 := e₁ p S₁ hS₁ i₁
    have h10 := h5.orients.mul_self (h5.corner_mem hS₁ hS₂) (isInvertible_together i₁ i₂)
    rw [one_mul] at h9
    rw [h7, ← h9, ← h6] at h8
    generalize ((σ (p, s) (p, t)).carried a b) (together S₁ S₂) = x at h8 h10
    linear_combination (1 - μ (p, s) * μ (p, t)) * h10 - x * h8
  have h5 (p s) : μ (p, s) = μ (p, q₀) := by
    linear_combination μ (p, q₀) * h4 p s q₀ - μ (p, s) * hμ (p, q₀)
  have h6 (p q) : μ (p, q₀) * μ (q, q₀) * (μ (p, q₀) * μ (q, q₀)) = 1 := by
    rw [mul_mul_mul_comm, hμ, hμ, one_mul]
  refine ⟨fun p q => ⟨fun S => μ (p, q₀) * μ (q, q₀) * σ₁ p q S⟩, fun p q =>
    (hσ₁ p q).of_isMultiple (c := μ (p, q₀) * μ (q, q₀)) (fun _ _ _ _ _ => rfl) (h6 p q),
    fun p q s t => ⟨(hσ _ _).carried (k _ _), h𝒟 p q s t, fun {_ _ _ _ S₁ S₂} hS₁ hS₂ i₁ i₂ => ?_⟩⟩
  have h7 := (hτ (p, s) (q, t)).together_eq hS₁ hS₂ i₁ i₂
  have h8 := h3 (p, s) (q, t) (together S₁ S₂) ((hτ (p, s) (q, t)).corner_mem hS₁ hS₂)
    (isInvertible_together i₁ i₂)
  rw [h5 p s, h5 q t, h7] at h8
  generalize ((σ (p, s) (q, t)).carried a b) (together S₁ S₂) = x at h8 ⊢
  change x = μ (p, q₀) * μ (q, q₀) * σ₁ p q S₁ * complexSigns J₂ K₂ S₂
  linear_combination -x * h6 p q - μ (p, q₀) * μ (q, q₀) * h8

end FurtherProofs.InstantonKnot
