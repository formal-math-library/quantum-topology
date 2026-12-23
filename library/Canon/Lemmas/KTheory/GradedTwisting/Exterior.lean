/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistingPower.Product
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.KTheory.GradedTwisting.Powers
import Canon.Lemmas.KTheory.GradedTwisting.Product

/-!
# The exterior product of graded twistings of simply connected spaces

In general the exterior product of twistings is the tensor product of bundles of graded algebras,
with the rule of signs.  On simply connected spaces, like the powers of a simply connected group,
it is the exterior product `KTheory.Twisting.exterior` of the bundles without their gradings.

## Main results

* `KTheory.GradedTwisting.exists_gradedProduct_exterior`: the exterior product of graded twistings.
-/

open Topology

namespace KTheory

variable {G X₁ X₂ X : Type} [Group G] [TopologicalSpace G] [PreconnectedSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- On a simply connected space a bundle of graded algebras is Morita equivalent to the bundle
without its grading. -/
theorem CompactOperatorBundle.Grading.isMoritaEquivalent_even_of_simplyConnectedSpace
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {H P : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
    {τ : CompactOperatorBundle G X H P} (α : τ.Grading) : α.IsMoritaEquivalent (even τ) := by
  obtain ⟨ε, h, h₁, h₂, h₃, h₄⟩ := α.isBundleMap.exists_involution α.map_map
  exact isMoritaEquivalent_even h h₁ h₂ h₃ h₄

/-- **The exterior product of graded twistings** `t₁` and `t₂` of simply connected spaces, for a
connected group, is the exterior product `t` of the twistings without their gradings.  Namely, `t`
has a grading `α` for which the degrees of `t₁` and `t₂` add up, and there are products `m a b` of
sections that act on `v ⊗ w` by the rule of signs, as `± a v ⊗ b w`, where the sign is `-` if `b`
and `v` are odd; here `v` is even if `e v = v` and odd if `e v = -v`, for the involutions `e` that
define the grading of `t₁`.  With this grading `t` is Morita equivalent to `t` without a grading. -/
theorem GradedTwisting.exists_gradedProduct_exterior [SimplyConnectedSpace X₁]
    [LocallyPathConnectedSpace X₁] [SimplyConnectedSpace X₂] [LocallyPathConnectedSpace X₂]
    (t₁ : GradedTwisting G X₁) (t₂ : GradedTwisting G X₂) (f : EquivariantMap G (X₁ × X₂) X)
    (hf : IsHomeomorph f.1) :
    ∃ μ, μ = t₁.toTwisting.exteriorPairing t₂.toTwisting f hf ∧
      ∃ (α : (t₁.toTwisting.exterior t₂.toTwisting f hf).bundle.Grading)
        (e : t₁.Frames → unitary (t₁.Fibre →L[ℂ] t₁.Fibre))
        (m : t₁.bundle.sectionAlgebra →ₗ[ℂ] t₂.bundle.sectionAlgebra →ₗ[ℂ]
          (t₁.toTwisting.exterior t₂.toTwisting f hf).bundle.sectionAlgebra),
        (∀ p q, α.map (μ.frame p q) = μ.frame (t₁.grading.map p) (t₂.grading.map q)) ∧
        (∀ p, e p * e p = 1 ∧ t₁.grading.map p = t₁.bundle.act p (e p) ∧
          ∀ g : G, e (g • p) = e p) ∧
        (∀ a b p q v w,
          (t₂.grading.onSections b = b →
            (m a b).1 (μ.frame p q) (μ.tensor v w) = μ.tensor (a.1 p v) (b.1 q w)) ∧
          (t₂.grading.onSections b = -b →
            (m a b).1 (μ.frame p q) (μ.tensor v w) =
              μ.tensor (a.1 p ((e p : t₁.Fibre →L[ℂ] t₁.Fibre) v)) (b.1 q w))) ∧
        α.IsMoritaEquivalent (.even _) := by
  have h : X₁ × X₂ ≃ₜ X := hf.homeomorph f.1
  have : SimplyConnectedSpace (X₁ × X₂) := SimplyConnectedSpace.prod
  have : SimplyConnectedSpace X := h.symm.toHomotopyEquiv.simplyConnectedSpace
  have : LocallyPathConnectedSpace X := h.symm.isOpenEmbedding.locallyPathConnectedSpace
  obtain ⟨α, e, m, h₁, h₂, h₃⟩ :=
    (t₁.toTwisting.exteriorPairing t₂.toTwisting f hf).exists_gradedProduct hf t₁.grading t₂.grading
  exact ⟨_, rfl, α, e, m, h₁, h₂, h₃, α.isMoritaEquivalent_even_of_simplyConnectedSpace⟩

end KTheory
