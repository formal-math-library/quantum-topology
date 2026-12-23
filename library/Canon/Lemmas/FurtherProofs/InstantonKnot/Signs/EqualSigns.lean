/-
Signs which are equal to signs in normal form.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.NormalSigns

/-!
# Signs which are equal to signs in normal form

Signs of the operators over a cylinder may have other values at operators which do not belong to
their classes.  This does not matter for their normal form.

## Main result

* `FurtherProofs.InstantonKnot.IsNormalLine.of_isMultiple_one`
-/

open Set

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {ι 𝓛 : Type*} {l : Filter ι} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
  {Y : ι → ι → Pieces E F (E × E) (F × F)} {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)} {Γ : Type*} [Group Γ]
  [MulAction Γ 𝓛] {a : Γ →* E ≃L[ℝ] E} {b : Γ →* F ≃L[ℝ] F} {C : Set 𝓛}
  {σ σ' τ : 𝓛 → 𝓛 → BorderFunction E F}

/-- **Signs which are equal to signs in normal form** have it, too. -/
theorem IsNormalLine.of_isMultiple_one (h : IsNormalLine l Y 𝒟 a b C τ σ)
    (hY : ∀ r s t, ∀ᶠ i in l, IsGlueing l (Y i) (𝒟 r t) (𝒟 r s) (𝒟 s t))
    (h𝒟 : ∀ g s t, ∀ T ∈ 𝒟 s t, (b g).toContinuousLinearMap ∘L T ∘L
      (a g).symm.toContinuousLinearMap ∈ 𝒟 (g • s) (g • t))
    (hσ : ∀ s t, IsMultiple 1 (𝒟 s t) (σ s t) (σ' s t)) : IsNormalLine l Y 𝒟 a b C τ σ' where
  orients s t := (h.orients s t).of_isMultiple (hσ s t) (one_mul 1)
  multiplies r s t := by
    filter_upwards [h.multiplies r s t, hY r s t] with i h1 h2
    exact h2.multiplies_of_isMultiple h1 (hσ r t) (hσ r s) (hσ s t) (one_mul 1) (one_mul 1)
  isKept g s t p q S hS i := by
    have h1 := hσ (g • s) (g • t) (carried (a g) (b g) S)
      (by rw [corner_carried]; exact h𝒟 g s t _ hS) (isInvertible_carried i)
    rw [hσ s t S hS i]
    refine h1.trans ?_
    rw [one_mul]
    exact (h.isKept g s t S hS i).trans (by rw [one_mul, one_mul])
  eq_given hs ht p q S hS i := by
    rw [hσ _ _ S hS i, h.eq_given hs ht S hS i, one_mul, one_mul]

end FurtherProofs.InstantonKnot
