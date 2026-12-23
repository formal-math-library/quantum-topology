/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.DualSkeleton.Comparison
import Canon.Lemmas.HQFT.OppositeInvolution

/-!
# The state sums of a theory and of the opposite theory

The state sum with holonomies of a closed manifold is the state sum of Turaev and Virelizier of the
manifold with the opposite orientation.  So the two are the values of theories that differ by
reversing all orientations.

## Main results

* `HQFT.isGradedStateSum_iff_opposite_isSkeletonSum`: the values of a theory on closed manifolds are
  the state sums with holonomies exactly if those of the opposite theory are the state sums of
  Turaev and Virelizier.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe u w w' v₁ u₁ v'

namespace HQFT

/-- **A theory and its opposite.** The values of a theory on closed X-manifolds are the state sums
with holonomies if and only if those of the theory with all orientations reversed are the state sums
`|M, g|_C` of Turaev and Virelizier. -/
theorem isGradedStateSum_iff_opposite_isSkeletonSum {k : Type w} [Field k] {G : Type w'} [Group G]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
    [IsAdditiveSpherical k C] {X : Type v'} [TopologicalSpace X] {x : X} (γ : Grading G C)
    (φ : FundamentalGroup.Concat X x ≃* G) (H : HQFT.{u} X x 2 k) :
    (∀ (W : XCobordism.{u} X x 2) (h₀ : IsEmpty W.xBase₀.M) (h₁ : IsEmpty W.xBase₁.M),
      IsGradedStateSum k γ φ W.orientation.toOrientation W.charMap
        (H.unitIso _ h₁ (H.τ W ((H.unitIso _ h₀).symm 1)))) ↔
    ∀ (W : XCobordism.{u} X x 2) (h₀ : IsEmpty W.xBase₀.M) (h₁ : IsEmpty W.xBase₁.M),
      IsSkeletonSum k γ φ W.orientation.toOrientation W.charMap
        (H.opposite.unitIso _ h₁ (H.opposite.τ W ((H.opposite.unitIso _ h₀).symm 1))) := by
  have key : ∀ (W : XCobordism.{u} X x 2) (h₀ : IsEmpty W.xBase₀.M) (h₁ : IsEmpty W.xBase₁.M),
      IsGradedStateSum k γ φ (Supplements.StateSumTheory.opposite W).orientation.toOrientation
        W.charMap (H.opposite.unitIso _ h₁ (H.opposite.τ W ((H.opposite.unitIso _ h₀).symm 1))) ↔
      IsSkeletonSum k γ φ W.orientation.toOrientation W.charMap
        (H.opposite.unitIso _ h₁ (H.opposite.τ W ((H.opposite.unitIso _ h₀).symm 1))) :=
    fun W h₀ h₁ => by
      rw [isGradedStateSum_iff_skeletonSum, ManifoldOrientation.toOrientation_reverse,
        Manifold.Orientation.neg_neg]
  refine ⟨fun h W h₀ h₁ => (key W h₀ h₁).1 (h (Supplements.StateSumTheory.opposite W) h₀ h₁),
    fun h W => ?_⟩
  rw [← W.opposite_opposite]
  exact fun h₀ h₁ => (key (Supplements.StateSumTheory.opposite W) h₀ h₁).2
    (h (Supplements.StateSumTheory.opposite W) h₀ h₁)

end HQFT
