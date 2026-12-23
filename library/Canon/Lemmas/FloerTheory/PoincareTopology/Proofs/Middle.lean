/-
The middle manifold of the triangle through the Poincaré sphere.
-/
import Canon.Lemmas.FloerTheory.PoincareTopology.Proofs.Lens
import Canon.Manifold3.LensSpace
import Canon.Manifold3.RationalHomologySphere

/-!
# The middle manifold of the triangle

The middle manifold of the triangle through the Poincaré sphere is the surgery on the key chain
with the coefficients `4/5`, `3`, `∞`.  It is a rational homology sphere and a lens space.

## Main results

* `FloerTheory.PoincareTopology.lensSpace_keyChain_middle`: the lens space of order seven.
-/

open scoped Manifold ContDiff
open Set Metric Manifold3

noncomputable section

namespace FloerTheory.PoincareTopology

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}

/-- **The middle manifold of the triangle.**  Surgery on the key chain with the coefficients
`4/5`, `3`, `∞` gives a rational homology sphere of order seven, homeomorphic to a lens
space. -/
theorem lensSpace_keyChain_middle [CompactSpace Y]
    (hL : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) KeyChain.tube ![4, 3, 1] ![5, 1, 0]
      oY) :
    IsRationalHomologySphere (𝓡 3) Y ∧ firstHomologyOrder Y = 7 ∧
      IsCoprime (7 : ℤ) 4 ∧ Nonempty (LensSpace 7 4 ≃ₜ Y) := by
  obtain ⟨he, h7⟩ := nonempty_homeomorph_lensSpace_keyChain hL
  have := hL.1
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PathConnectedSpace Y := hL.pathConnectedSpace
  refine ⟨⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
    Nat.finite_of_card_ne_zero (α := _) ?_⟩, h7, Int.isCoprime_iff_gcd_eq_one.2 (by decide), he⟩
  rw [firstHomologyOrder] at h7
  omega

end FloerTheory.PoincareTopology

end
