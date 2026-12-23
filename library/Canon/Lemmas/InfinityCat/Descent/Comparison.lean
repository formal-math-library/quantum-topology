import Canon.Lemmas.InfinityCat.AugmentedSections

/-!
# The comparison map through the sections

The comparison map to the totalisation is, up to natural equivalence, an inverse of the evaluation
of coCartesian sections at `[-1]` followed by restriction to the simplex category, so adjoints of
that restriction pass to it.

## Main results

* `InfinityCat.IsTotalizationComparison.exists_isEquivalence_comp`
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {X : SSet.{u}} {p : X ⟶ nerve (AsSmall.{u} AugmentedSimplexCategory)} [InnerFibration p]

/-- The comparison map factors, up to natural equivalence, as an equivalence with the sections over
the augmented simplex category followed by restriction. -/
theorem IsTotalizationComparison.exists_isEquivalence_comp (hp : IsCoCartesianFibration p)
    {θ : augmentationCategory p ⟶ totalization p} (hθ : IsTotalizationComparison p θ) :
    ∃ Φ : augmentationCategory p ⟶ augmentedSections p, IsEquivalence Φ.hom ∧
      AreNaturallyEquivalent θ.hom (Φ.hom ≫ (restrictToTotalization p).hom) := by
  have : Quasicategory (augmentationCategory p).obj := (augmentationCategory p).property
  have : Quasicategory (augmentedSections p).obj := (augmentedSections p).property
  have : Quasicategory (totalization p).obj := (totalization p).property
  obtain ⟨hA, hB, g, h₁, h₂⟩ := isEquivalence_evalPoint p hp
  refine ⟨ObjectProperty.homMk g, ⟨hB, hA, (evalPoint p).hom, h₂.symm, h₁.symm⟩, ?_⟩
  have a := h₂.symm.comp_right θ.hom
  rw [Category.id_comp, Category.assoc] at a
  exact a.trans (AreNaturallyEquivalent.comp_left hθ g)

end InfinityCat
