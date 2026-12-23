/-
Half-densities of a product of graded spaces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.ProductBasis

/-!
# Half-densities of a product

Half-densities of two graded spaces have a product, a half-density of the product space.

## Main results

* `FurtherNotions.OddSymplectic.existsUnique_isHalfDensity_prod`
-/

open Module BVBFV Set

noncomputable section

namespace FurtherNotions.OddSymplectic

variable {V₁ V₂ : ℤ → Type} [∀ g, AddCommGroup (V₁ g)] [∀ g, Module ℝ (V₁ g)]
  [∀ g, AddCommGroup (V₂ g)] [∀ g, Module ℝ (V₂ g)]

/-- **Half-densities of a product**: half-densities `Ψ₁` and `Ψ₂` of the factors have exactly one
product, the half-density with the value `Ψ₁ e₁ * Ψ₂ e₂` at the bases that consist of the vectors of
`e₁` and `e₂`. -/
theorem existsUnique_isHalfDensity_prod [∀ g, FiniteDimensional ℝ (V₁ g)]
    [∀ g, FiniteDimensional ℝ (V₂ g)] (hfin₁ : {g | Nontrivial (V₁ g)}.Finite)
    (hfin₂ : {g | Nontrivial (V₂ g)}.Finite) {Ψ₁ : GradedBasis V₁ → ℝ} {Ψ₂ : GradedBasis V₂ → ℝ}
    (h₁ : IsHalfDensity Ψ₁) (h₂ : IsHalfDensity Ψ₂) :
    ∃! Ψ : GradedBasis (fun g => V₁ g × V₂ g) → ℝ, IsHalfDensity Ψ ∧ ∀ e₁ e₂ e,
      (∀ g, range (e g) = range (fun i => ((e₁ g i, 0) : V₁ g × V₂ g)) ∪
        range (fun i => ((0, e₂ g i) : V₁ g × V₂ g))) → Ψ e = Ψ₁ e₁ * Ψ₂ e₂ := by
  let u₁ : GradedBasis V₁ := fun g => finBasis ℝ (V₁ g)
  let u₂ : GradedBasis V₂ := fun g => finBasis ℝ (V₂ g)
  obtain ⟨u, hu⟩ := exists_productBasis u₁ u₂
  have hfin : {g | Nontrivial (V₁ g × V₂ g)}.Finite := (hfin₁.union hfin₂).subset fun g hg => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_nontrivial_iff_subsingleton] at h
    have := h.1
    have := h.2
    exact not_nontrivial (V₁ g × V₂ g) hg
  refine ⟨fun e => |berezinian u e| ^ (1 / 2 : ℝ) • (Ψ₁ u₁ * Ψ₂ u₂),
    ⟨isHalfDensity_extend hfin u _, fun e₁ e₂ e he => ?_⟩, fun Ψ hΨ => ?_⟩
  · beta_reduce
    rw [h₁ u₁ e₁, h₂ u₂ e₂, abs_berezinian_of_productBasis hfin₁ hfin₂ hu he,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    simp only [smul_eq_mul]
    ring
  · exact funext fun e => by rw [hΨ.1 u e, hΨ.2 u₁ u₂ u hu]

end FurtherNotions.OddSymplectic
