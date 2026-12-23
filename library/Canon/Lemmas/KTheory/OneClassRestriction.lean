/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ScalarTwisting
import Canon.Lemmas.KTheory.UnitClass
import Canon.Lemmas.KTheory.UnitalRestriction

/-!
# The class of the section one read for another group

Reading a twisting for another group keeps the class of the section one; for twistings by `ℂ` it
has rank one everywhere and lies in the twisted group.

## Main results

* `KTheory.CompactOperatorBundle.alongK0_oneClass`
* `KTheory.CompactOperatorBundle.rankAt_oneClass_eq_one`
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-- Read for another group, the class of the section one is the class of the section one. -/
theorem alongK0_oneClass {G' G X H P : Type*} [Group G'] [Group G] [TopologicalSpace G']
    [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P) (φ : G' →ₜ* G)
    (h : τ.IsSection 1) :
    τ.alongK0 φ (τ.oneClass h) =
      (τ.along φ).oneClass (τ.alongSection φ (⟨1, h⟩ : τ.sectionAlgebra)).2 := by
  refine ((congrArg _ (equivariantK0.restrict_of φ _)).trans (equivariantK0.map_of _ _ _)).trans ?_
  refine equivariantK0.of_eq_of_rank_one rfl rfl (fun _ _ _ _ => ?_) rfl rfl
  change τ.alongUnit φ ((⟨1, h⟩ : τ.sectionAlgebra) : Unitization ℂ τ.sectionAlgebra) =
    ((τ.alongSection φ ⟨1, h⟩ : (τ.along φ).sectionAlgebra) :
      Unitization ℂ (τ.along φ).sectionAlgebra)
  simp [alongUnit]

/-- For a twisting by `ℂ` the class of the section one has rank one at every frame. -/
theorem rankAt_oneClass_eq_one {G X P : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace P]
    [MulAction G P] (τ : CompactOperatorBundle G X ℂ P) (p : P) (h : τ.IsSection 1) :
    τ.rankAt p (τ.oneClass h) = 1 := by
  rw [oneClass, rankAt_of]
  change τ.valueAt p (Matrix.trace (Matrix.of fun _ _ : Fin 1 =>
    ((⟨1, h⟩ : τ.sectionAlgebra) : Unitization ℂ τ.sectionAlgebra))) = 1
  simp [Matrix.trace, valueAt_apply]

end KTheory.CompactOperatorBundle

end
