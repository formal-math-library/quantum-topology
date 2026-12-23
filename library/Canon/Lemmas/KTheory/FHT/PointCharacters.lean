/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.LineSection
import Canon.Lemmas.KTheory.FHT.VertexExtension

/-!
# Classes at a point are given by their characters along the torus

Over a point fixed by a torus that is the whole group the extension of a frame is the kernel times
the lift of the torus by a splitting, and twisted classes are equivariant for the kernel.  So a
class of the point is determined by its character at the lifts.

## Main results

* `KTheory.CompactOperatorBundle.eq_of_character_lift_eq`: the classes with equal characters at
  the lifts are equal.
-/

open Function
open scoped ZeroAtInfty

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {ι G X P H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [Subsingleton X] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P} {a : (ι → ℝ) → G}

/-- **A class of a point is determined by its character at the lifts of the torus.** -/
theorem eq_of_character_lift_eq (hsurj : Surjective a) (S : τ.TorusSplitting a) {j m : ℕ}
    (hj : j = 2 * m) {x y : (τ.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0}
    (h : ∀ z, equivariantK0.character (S.lift z) (τ.pointEquiv S.frame hj x :
          equivariantK0 (1 : τ.FrameExtension S.frame →* (ℂ →ₐ[ℂ] ℂ))) =
        equivariantK0.character (S.lift z) (τ.pointEquiv S.frame hj y :
          equivariantK0 (1 : τ.FrameExtension S.frame →* (ℂ →ₐ[ℂ] ℂ)))) : x = y := by
  refine (τ.pointEquiv S.frame hj).injective (Subtype.ext
    (equivariantK0.eq_of_character_eq fun e => ?_))
  obtain ⟨z, hz⟩ := hsurj (τ.frameHom S.frame e)
  have hk : τ.frameHom S.frame ((S.lift z)⁻¹ * e) = 1 := by
    rw [map_mul, map_inv, S.frameHom_lift, hz, inv_mul_cancel]
  rw [← mul_inv_cancel_left (S.lift z) e,
    character_mul_of_map_eq_one hk _ (τ.pointEquiv S.frame hj x).2,
    character_mul_of_map_eq_one hk _ (τ.pointEquiv S.frame hj y).2, h z]

end KTheory.CompactOperatorBundle
