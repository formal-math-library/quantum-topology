/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs
import Canon.Lemmas.HQFT.DualSkeleton.Opposite

/-!
# The state sum theory for both orientations

The main theorem gives a homotopy quantum field theory whose values on closed manifolds are the
state sums with holonomies, in which the faces of a tetrahedron are oriented as its boundary.  With
all orientations reversed this theory has the state sums of Turaev and Virelizier as values.

## Main results

* `HQFT.exists_stateSumHQFT_and_opposite`: the main theorem for both orientations.
* `HQFT.exists_skeletonSumHQFT`: the theory with the state sums on skeletons.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe u w w' v₁ u₁ v'

namespace HQFT

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {X : Type v'}
  [TopologicalSpace X] (x : X) (T : PointedEilenbergMacLaneOne G X x) {C : Type u₁}
  [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  (γ : Grading G C) (hγ : γ.IsGFusion k) (n : G → ℕ) (S : ∀ a, Fin (n a) → C)
  (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
  (hdim : ∑ i, _root_.StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2 ≠ 0)

include hγ hdim

/-- **The state sum HQFT for both orientations.**  There is a theory `H` as in the main theorem
`HQFT.exists_stateSumHQFT`, such that the theory with all orientations reversed has as value on
every closed X-manifold `(M, g)` the state sum `|M, g|_C` of Turaev and Virelizier, for the
orientation of `M`.
First proved or stated (we believe): Turaev, Virelizier (2012), On 3-dimensional homotopy quantum field theory, I. -/
theorem exists_stateSumHQFT_and_opposite :
    ∃ H : HQFT.{u} X x 2 k, (∀ (W : XCobordism.{u} X x 2) (h₀ : IsEmpty W.xBase₀.M)
      (h₁ : IsEmpty W.xBase₁.M),
      IsGradedStateSum k γ T.fundamentalGroupEquiv W.orientation.toOrientation W.charMap
        (H.unitIso _ h₁ (H.τ W ((H.unitIso _ h₀).symm 1))) ∧
      IsSkeletonSum k γ T.fundamentalGroupEquiv W.orientation.toOrientation W.charMap
        (H.opposite.unitIso _ h₁ (H.opposite.τ W ((H.opposite.unitIso _ h₀).symm 1)))) ∧
      (Subsingleton G →
        DefectTQFT.IsTuraevViroTheory (fun i => ⟨S 1 i, (hS 1).end_scalar i⟩) H) := by
  obtain ⟨H, hH, hG⟩ := exists_stateSumHQFT_proved x T γ hγ n S hS hdim
  exact ⟨H, fun W h₀ h₁ => ⟨hH W h₀ h₁,
    (isGradedStateSum_iff_opposite_isSkeletonSum γ _ H).1 hH W h₀ h₁⟩, hG⟩

include hS

/-- **The state sums of Turaev and Virelizier on skeletons are the values of a theory**, for the
same orientation of the manifold. -/
theorem exists_skeletonSumHQFT :
    ∃ H : HQFT.{u} X x 2 k, ∀ (W : XCobordism.{u} X x 2) (h₀ : IsEmpty W.xBase₀.M)
      (h₁ : IsEmpty W.xBase₁.M),
      IsSkeletonSum k γ T.fundamentalGroupEquiv W.orientation.toOrientation W.charMap
        (H.unitIso _ h₁ (H.τ W ((H.unitIso _ h₀).symm 1))) := by
  obtain ⟨H, hH, -⟩ := exists_stateSumHQFT_and_opposite x T γ hγ n S hS hdim
  exact ⟨H.opposite, fun W h₀ h₁ => (hH W h₀ h₁).2⟩

end HQFT
