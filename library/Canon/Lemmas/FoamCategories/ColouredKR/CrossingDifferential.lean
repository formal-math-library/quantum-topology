import Canon.Lemmas.FoamCategories.ColouredKR.CrossingNonnull

/-!
# The complex of a coloured crossing exists

For all colours, both signs and every `N` there is a family of maps that satisfies the conditions
on the differential of the complex of a crossing.

## Main results

* `FoamCat.exists_isCrossingDifferential_atLeast`: a family that does not lower sizes.
* `FoamCat.exists_isCrossingDifferential`: the existence.
-/

namespace FoamCat

variable (K : Type) [Field K] [CharZero K]

open scoped Classical in
/-- A morphism of degree `1` at each step of a crossing, and zero elsewhere. -/
noncomputable def stepFamily (N a b : ℕ) (positive : Bool) (t t' : CrossingState a b) :
    (crossingWeb a b t).Space K →ₗ[K] (crossingWeb a b t').Space K :=
  if h : CrossingStep positive t t' then (exists_stepMorphism (K := K) N h).choose else 0

/-- The chosen maps are morphisms of their steps. -/
theorem isStepMorphism_stepFamily {N a b : ℕ} {positive : Bool} {t t' : CrossingState a b}
    (h : CrossingStep positive t t') :
    IsStepMorphism N positive t t' (stepFamily K N a b positive t t') := by
  rw [stepFamily, dif_pos h]
  exact (exists_stepMorphism (K := K) N h).choose_spec

/-- **The complex of a coloured crossing exists with maps that do not lower sizes.** -/
theorem exists_isCrossingDifferential_atLeast (N a b : ℕ) (positive : Bool) :
    ∃ χ : ∀ t t' : CrossingState a b,
      (crossingWeb a b t).Space K →ₗ[K] (crossingWeb a b t').Space K,
      IsCrossingDifferential K N a b positive χ ∧
        ∀ t t', CrossingStep positive t t' → ∀ i x, Koszul.InCard i x →
          Koszul.AtLeast i (χ t t' x) := by
  refine ⟨stepFamily K N a b positive, ⟨fun t t' h => ?_, fun t t' t'' h h' => ?_⟩,
    fun t t' h => (isStepMorphism_stepFamily K h).2.1⟩
  · exact ⟨(isStepMorphism_stepFamily K h).1, fun hN hN' =>
      not_isNullHomotopic_stepMorphism h hN hN' (isStepMorphism_stepFamily K h)⟩
  · exact isNullHomotopic_comp_stepMorphism h h' (isStepMorphism_stepFamily K h)
      (isStepMorphism_stepFamily K h')

/-- **The complex of a coloured crossing exists.** -/
theorem exists_isCrossingDifferential (N a b : ℕ) (positive : Bool) :
    ∃ χ : ∀ t t' : CrossingState a b,
      (crossingWeb a b t).Space K →ₗ[K] (crossingWeb a b t').Space K,
      IsCrossingDifferential K N a b positive χ :=
  let ⟨χ, h, _⟩ := exists_isCrossingDifferential_atLeast K N a b positive
  ⟨χ, h⟩

end FoamCat
