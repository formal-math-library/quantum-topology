/-
The index of operators over a line with a Green operator.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Glueing
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Intertwined

/-!
# The index of operators over a line

The operators `1 + b R` whose terms have two given limits have one index. If they are glued, then
the indices add up.

## Main results

* `FurtherProofs.InstantonKnot.IsGlueing.index_eq_add`: the index of glued operators.
* `FurtherProofs.InstantonKnot.IsGreen.index_eq_add`: the indices of three limits.
-/

open Filter Module Topology
open FurtherProofs.PropertyP
open ContinuousLinearMap (IsFredholm)
open scoped BoundedContinuousFunction

noncomputable section

namespace FurtherProofs.InstantonKnot

section Glueing

variable {ι : Type*} {l : Filter ι} {E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace E]
  [CompleteSpace F] {𝒟 : Set (E →L[ℝ] F)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Set (E₂ →L[ℝ] F₂)}
  {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {T : E →L[ℝ] F} {T₁ : E₁ →L[ℝ] F₁} {T₂ : E₂ →L[ℝ] F₂}

/-- The index of the operators in a class. -/
theorem IsOperatorClass.isFredholm_index (h : IsOperatorClass 𝒟) {p q : ℕ}
    {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : corner S ∈ 𝒟) (hi : S.IsInvertible)
    (hT : T ∈ 𝒟) : IsFredholm T ∧ T.toLinearMap.index = (q : ℤ) - p := by
  have h1 := isFredholm_of_prod hi
  have h2 := FloerAnalysis.isFredholm_add_compact h1.1
    (isCompactOperator_of_mem_approximable (h.sub_mem hS hT))
  rw [finrank_fin_fun, finrank_fin_fun] at h1
  rw [← h1.2]
  rwa [corner, add_sub_cancel] at h2

/-- **The index of glued operators** is the sum of the indices. -/
theorem IsGlueing.index_eq_add [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂]
    [CompleteSpace F₂] [l.NeBot] (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) (hT : T ∈ 𝒟) (h₁ : T₁ ∈ 𝒟₁)
    (h₂ : T₂ ∈ 𝒟₂) : T.toLinearMap.index = T₁.toLinearMap.index + T₂.toLinearMap.index := by
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := h.first.exists_isInvertible
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := h.second.exists_isInvertible
  obtain ⟨ε, hε, h1⟩ := h.isExhausting.exists_isInvertible_glued (isInvertible_together i₁ i₂)
  obtain ⟨i, h1, T', hT', h3⟩ := (h1.and (h.exists_isSplit hS₁ hS₂ hε)).exists
  rw [corner_together] at h1
  have h4 := h1 T' h3
  have h5 := (h.whole.isFredholm_index (by rwa [Pieces.corner_glued]) h4 hT).2
  rw [h5, (h.first.isFredholm_index hS₁ i₁ h₁).2, (h.second.isFredholm_index hS₂ i₂ h₂).2]
  push_cast
  ring

end Glueing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {R K K' : SquarePaths H →L[ℝ] SquarePaths H} {σ : ℝ} {β₀ β₁ β₂ : H →L[ℝ] H}

/-- **The indices add up** if three limits follow each other. -/
theorem IsGreen.index_eq_add (hR : IsGreen R) (hσ : σ * σ = 1)
    (h₀ : (greenOperator R (.const ℝ β₀)).IsInvertible)
    (h₁ : (greenOperator R (.const ℝ β₁)).IsInvertible)
    (h₂ : (greenOperator R (.const ℝ β₂)).IsInvertible) {K'' : SquarePaths H →L[ℝ] SquarePaths H}
    (hK : K ∈ greenOperators σ R β₀ β₁) (hK' : K' ∈ greenOperators σ R β₁ β₂)
    (hK'' : K'' ∈ greenOperators σ R β₀ β₂) :
    K''.toLinearMap.index = K.toLinearMap.index + K'.toLinearMap.index :=
  (hR.isGlueing hσ 0 h₀ h₁ h₂).index_eq_add hK'' hK hK'

/-- The index in the other direction. -/
theorem IsGreen.index_add_eq_zero (hR : IsGreen R) (hσ : σ * σ = 1)
    (h₀ : (greenOperator R (.const ℝ β₀)).IsInvertible)
    (h₁ : (greenOperator R (.const ℝ β₁)).IsInvertible)
    (hK : K ∈ greenOperators σ R β₀ β₁) (hK' : K' ∈ greenOperators σ R β₁ β₀) :
    K.toLinearMap.index + K'.toLinearMap.index = 0 := by
  rw [← hR.index_eq_add hσ h₀ h₁ h₀ hK hK' (const_mem_greenOperators σ R β₀)]
  obtain ⟨e, he⟩ := h₀
  rw [← he]
  exact e.toLinearEquiv.index_eq_zero

end FurtherProofs.InstantonKnot
