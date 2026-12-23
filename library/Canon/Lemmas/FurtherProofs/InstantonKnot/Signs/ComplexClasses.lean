/-
Complex signs for classes of operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexGlued
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingClasses

/-!
# Complex signs for classes of operators

Operators which are complex linear up to limits of operators of finite rank have a complex sign.  It
orients classes of such operators, also if they move with a parameter, and multiplies when operators
are glued.

## Main results

* `FurtherProofs.InstantonKnot.IsOperatorClass.orients_complexSigns`,
  `FurtherProofs.InstantonKnot.IsMoving.orientsMoving_complexSigns`: they orient classes of
  operators.
* `FurtherProofs.InstantonKnot.IsExhausting.exists_complexSigns_eq`: **complex signs multiply**.
-/

open Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {J₁ : E₁ →L[ℝ] E₁} {J₁' : F₁ →L[ℝ] F₁}
  {J₂ : E₂ →L[ℝ] E₂} {J₂' : F₂ →L[ℝ] F₂} {𝒟 : Set (E →L[ℝ] F)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)}
  {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {ι : Type*} {l : Filter ι} {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)}

variable [CompleteSpace E] [CompleteSpace F]

/-- **The complex signs orient** a class of operators which are almost complex linear. -/
theorem IsOperatorClass.orients_complexSigns (h𝒟 : IsOperatorClass 𝒟) (hJ : J ∘L J = -.id ℝ E)
    (hJ' : J' ∘L J' = -.id ℝ F) (h : ∀ T ∈ 𝒟, IsAlmostComplex J J' T) :
    Orients 𝒟 (complexSigns J J') where
  mul_eq_sign {p q p' q' S S'} hS hS' i i' := by
    have k := prodMap_comp_self hJ Tail.I_comp_I
    have k' := prodMap_comp_self hJ' Tail.I_comp_I
    have h1 := isAlmostComplex_padded hJ hJ' i (h _ hS)
    have h2 := complexSign_mul_relSign k k' (isInvertible_padded i) (isInvertible_padded i') h1
      (padded_sub_padded_mem i i' (h𝒟.sub_mem hS hS'))
    change complexSign _ _ (padded S) * complexSign _ _ (padded S') = _
    rw [← h2, ← mul_assoc]
    rcases complexSign_eq_one_or k k' (isInvertible_padded i) h1 with h3 | h3 <;>
      simp [h3, sign]

/-- **The complex signs orient** classes of operators which move with a parameter. -/
theorem IsMoving.orientsMoving_complexSigns {Z : Type*} [TopologicalSpace Z] {D : Z → E →L[ℝ] F}
    {𝒟 : Z → Set (E →L[ℝ] F)} (h𝒟 : IsMoving D 𝒟) (hJ : J ∘L J = -.id ℝ E)
    (hJ' : J' ∘L J' = -.id ℝ F) (h : ∀ z, ∀ T ∈ 𝒟 z, IsAlmostComplex J J' T) :
    OrientsMoving D 𝒟 fun _ => complexSigns J J' := by
  refine ⟨h𝒟, fun z => (h𝒟.isOperatorClass z).orients_complexSigns hJ hJ' (h z),
    fun {z p q S} hS i => ?_⟩
  have h1 := tendsto_moved h𝒟.continuous z S
  filter_upwards [h1.eventually i.eventually_nhds, h1.eventually
    (continuous_padded.continuousAt.eventually (eventually_complexSign_eq
      (prodMap_comp_self hJ Tail.I_comp_I) (prodMap_comp_self hJ' Tail.I_comp_I)
      (isInvertible_padded i) (isAlmostComplex_padded hJ hJ' i (h z _ hS))))] with z' i' h2
  exact h2 (isAlmostComplex_padded hJ hJ' i' (h z' _ (h𝒟.corner_moved_mem hS z')))

/-- The index of operators which are almost complex linear is even. -/
theorem hasParity_of_isAlmostComplex (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
    (h : ∀ T ∈ 𝒟, IsAlmostComplex J J' T) : HasParity 𝒟 0 := fun _ _ _ hS i =>
  ZMod.natCast_eq_zero_iff_even.2 (even_add_of_isAlmostComplex hJ hJ' i (h _ hS))

variable [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]

/-- **Complex signs multiply** if operators are glued, also over manifolds which change. -/
theorem IsExhausting.exists_complexSigns_eq {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)] {J : ∀ i, E i →L[ℝ] E i}
    {J' : ∀ i, F i →L[ℝ] F i} {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)}
    {𝒟 : ∀ i, Set (E i →L[ℝ] F i)} (hP : IsExhausting l P)
    (hPJ : ∀ᶠ i in l, (P i).IsComplex (J i) (J' i) (J₁.prodMap J₂) (J₁'.prodMap J₂'))
    (hJ : ∀ i, J i ∘L J i = -.id ℝ (E i)) (hJ' : ∀ i, J' i ∘L J' i = -.id ℝ (F i))
    (hJ₁ : J₁ ∘L J₁ = -.id ℝ E₁) (hJ₁' : J₁' ∘L J₁' = -.id ℝ F₁) (hJ₂ : J₂ ∘L J₂ = -.id ℝ E₂)
    (hJ₂' : J₂' ∘L J₂' = -.id ℝ F₂) (h : ∀ i, ∀ T ∈ 𝒟 i, IsAlmostComplex (J i) (J' i) T)
    (h₁ : ∀ T ∈ 𝒟₁, IsAlmostComplex J₁ J₁' T) (h₂ : ∀ T ∈ 𝒟₂, IsAlmostComplex J₂ J₂' T)
    ⦃p₁ q₁ p₂ q₂ : ℕ⦄ (S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ))
    (S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)) (hS₁ : corner S₁ ∈ 𝒟₁) (hS₂ : corner S₂ ∈ 𝒟₂)
    (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible) :
    ∃ ε > 0, ∀ᶠ i in l, ∀ T ∈ 𝒟 i, (P i).IsSplit T ((corner S₁).prodMap (corner S₂)) ε →
      complexSigns (J i) (J' i) ((P i).glued T (together S₁ S₂)) =
        (-1) ^ (p₁ * (p₂ + q₂)) * (1 * (complexSigns J₁ J₁' S₁ * complexSigns J₂ J₂' S₂)) := by
  have c₁₂ := corner_together (S₁ := S₁) (S₂ := S₂)
  obtain ⟨ε, hε, h3⟩ := hP.exists_complexSign_padded_eq hPJ hJ hJ' (prodMap_comp_self hJ₁ hJ₂)
    (prodMap_comp_self hJ₁' hJ₂') (isInvertible_together i₁ i₂)
      (c₁₂ ▸ (h₁ _ hS₁).prodMap (h₂ _ hS₂))
  rw [c₁₂] at h3
  refine ⟨ε, hε, h3.mono fun i hi T hT hTs => (hi T hTs (h i T hT)).trans ?_⟩
  rw [complexSign_padded_together hJ₁ hJ₁' hJ₂ hJ₂' i₁ i₂ (h₁ _ hS₁) (h₂ _ hS₂),
    ((even_add_of_isAlmostComplex hJ₂ hJ₂' i₂ (h₂ _ hS₂)).mul_left p₁).neg_one_pow, one_mul,
    one_mul]
  rfl

end FurtherProofs.InstantonKnot
