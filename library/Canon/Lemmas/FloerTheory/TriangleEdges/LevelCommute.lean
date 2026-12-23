/-
Chain maps of a flavour from coefficients that commute with the differentials.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Equivalence
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws

/-!
# Chain maps from convolutions

Coefficients that vanish for negative multiplicities and commute with those of the differentials
give a chain map commuting with `U` on each flavour whose levels are bounded below, and on all
flavours when finitely many multiplicities occur.

## Main results

* `FloerTheory.TriangleEdges.levelMap_commute`: the chain map.
-/

open HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.TriangleEdges

variable {R : Type*} [CommRing R] {G G' : Type*} [Finite G] [Finite G']
  {a : G → G → ℤ → R} {F : G → G' → ℤ → R} {b : G' → G' → ℤ → R}

/-- **A chain map commuting with `U`** from a convolution identity. -/
theorem levelMap_commute (f : Flavour) (ha : ∀ x y n, n < 0 → a x y n = 0)
    (hF : ∀ x y n, n < 0 → F x y n = 0) (hb : ∀ x y n, n < 0 → b x y n = 0)
    (hfin : (-1 : ℤ) ∈ f.levels → FlavourLevels.HasFiniteSupport a ∧
      FlavourLevels.HasFiniteSupport F ∧ FlavourLevels.HasFiniteSupport b)
    (h : FlavourLevels.convolve a F = FlavourLevels.convolve F b) :
    levelMap F f.levels ∘ₗ levelDifferential a f.levels =
        levelDifferential b f.levels ∘ₗ levelMap F f.levels ∧
      levelMap F f.levels ∘ₗ lowerLevel R G f.levels =
        lowerLevel R G' f.levels ∘ₗ levelMap F f.levels := by
  have := FlavourLevels.ordConnected_levels f
  obtain ⟨sa, sF, sb, sc⟩ : FlavourLevels.IsSummable a f.levels ∧
      FlavourLevels.IsSummable F f.levels ∧ FlavourLevels.IsSummable b f.levels ∧
      FlavourLevels.IsSummable (FlavourLevels.convolve a F) f.levels := by
    by_cases hm : (-1 : ℤ) ∈ f.levels
    · obtain ⟨h₁, h₂, h₃⟩ := hfin hm
      exact ⟨h₁.isSummable _, h₂.isSummable _, h₃.isSummable _, (h₁.convolve h₂).isSummable _⟩
    · have hL : BddBelow f.levels := by
        rcases f.levels_eq with e | e | e | e <;> rw [e] at hm ⊢
        all_goals first
          | exact bddBelow_singleton
          | exact bddBelow_Ici
          | exact absurd (by simp) hm
      refine ⟨FlavourLevels.isSummable_of_bddBelow ha hL, FlavourLevels.isSummable_of_bddBelow hF hL,
        FlavourLevels.isSummable_of_bddBelow hb hL,
        FlavourLevels.isSummable_of_bddBelow (fun x y n hn => ?_) hL⟩
      simp [FlavourLevels.convolve, Finset.Icc_eq_empty (by omega : ¬ (0 : ℤ) ≤ n)]
  refine ⟨?_, LinearMap.ext fun v => (FlavourLevels.lowerLevel_levelMap f sF hF v).symm⟩
  show levelMap F f.levels ∘ₗ levelMap a f.levels = levelMap b f.levels ∘ₗ levelMap F f.levels
  rw [FlavourLevels.levelMap_comp ha hF sa sF sc, FlavourLevels.levelMap_comp hF hb sF sb (h ▸ sc),
    h]

end FloerTheory.TriangleEdges

end
