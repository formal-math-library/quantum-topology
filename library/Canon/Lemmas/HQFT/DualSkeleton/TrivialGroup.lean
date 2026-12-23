/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SharedLemmasB.TrivialHolonomy
import Canon.Lemmas.HQFT.DualSkeleton.Comparison

/-!
# State sums on skeletons for a simply connected target

If the target is path connected with trivial fundamental group, then the state sum of Turaev and
Virelizier on the skeletons dual to triangulations does not see the map to the target: it is the
invariant of Barrett and Westbury of the manifold, with the same orientation.

## Main results

* `HQFT.isSkeletonSum_iff_isManifoldInvariant`: the two invariants agree.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {G : Type w'} [Group G]
  [Subsingleton G]

/-- **The state sum on skeletons is the invariant of Barrett and Westbury**, for the same
orientation of the manifold, when the target is path connected and its fundamental group is
trivial. -/
theorem isSkeletonSum_iff_isManifoldInvariant {γ : Grading G C} (hγ : γ.IsGFusion k)
    (φ : FundamentalGroup.Concat X x ≃* G) {M : Type u} [TopologicalSpace M] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) (g : C(M, X)) (z : k) :
    IsSkeletonSum k γ φ o g z ↔ StateSum.IsManifoldInvariant k C M o z := by
  have h := isGradedStateSum_iff_skeletonSum γ φ (-o) g z
  rw [Manifold.Orientation.neg_neg] at h
  rw [← h, SharedLemmasB.TrivialHolonomy.isGradedStateSum_iff_isManifoldInvariant hγ,
    Manifold.Orientation.neg_neg]

end HQFT

end
