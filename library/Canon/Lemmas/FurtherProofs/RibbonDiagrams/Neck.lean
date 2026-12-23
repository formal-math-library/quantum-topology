/-
Three-manifolds completed by a neck.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Necks

The result of a surgery on a framed zero-sphere of a three-manifold is the manifold without two
points, completed by a neck: near the middle sphere of the neck it has as coordinates a time and a
direction, and the points of positive and of negative time are those of two balls in polar
coordinates.

## Main definitions

* `FurtherProofs.RibbonDiagrams.IsNeck`: a neck between two balls.
-/

open Set Function Metric
open scoped Manifold ContDiff

namespace FurtherProofs.RibbonDiagrams

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The manifold `N` is `M` without the centres of two balls, completed by a neck: `G` gives the
coordinates of the neck, a time and a direction, and `i` carries the points of positive and of
negative time to those of the balls `b true` and `b false` in polar coordinates. -/
structure IsNeck (i : N → M) (G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N)
    (b : Bool → EuclideanSpace ℝ (Fin 3) → M) : Prop where
  contMDiffOn_neck : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ G (Ioo (-1) 1 ×ˢ univ)
  bijective_mfderiv_neck : ∀ q ∈ Ioo (-1 : ℝ) 1 ×ˢ
    (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) G q)
  injOn_neck : InjOn G (Ioo (-1) 1 ×ˢ univ)
  contMDiffOn_ball : ∀ j, ContMDiffOn (𝓡 3) (𝓡 3) ∞ (b j) (ball 0 1)
  bijective_mfderiv_ball : ∀ j, ∀ y ∈ ball 0 1, Bijective (mfderiv (𝓡 3) (𝓡 3) (b j) y)
  injOn_ball : ∀ j, InjOn (b j) (ball 0 1)
  disjoint_ball : Disjoint (b true '' ball 0 1) (b false '' ball 0 1)
  isLocalDiffeomorphOn : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ i (G '' ({0} ×ˢ univ))ᶜ
  injOn_compl : InjOn i (G '' ({0} ×ˢ univ))ᶜ
  image_compl : i '' (G '' ({0} ×ˢ univ))ᶜ = (range fun j => b j 0)ᶜ
  apply_neck : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    i (G (s, v)) = b true (s • (v : EuclideanSpace ℝ (Fin 3))) ∧
      i (G (-s, v)) = b false (s • (v : EuclideanSpace ℝ (Fin 3)))

end FurtherProofs.RibbonDiagrams
