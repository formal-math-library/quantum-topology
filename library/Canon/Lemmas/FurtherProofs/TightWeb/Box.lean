/-
Boxes in which a sphere is vertical over finitely many circles.
-/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Vertical spheres in a box

A box is a smooth product of a disc and an interval in a 3-manifold, with finitely many disjoint
circles in its middle disc; a surface is vertical when it meets the box in cylinders over circles.

## Main definitions

* `FurtherProofs.TightWeb.CircleBox`, with `IsVertical`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

/-- A coordinate box with finitely many disjoint circles in its middle disc. -/
structure CircleBox (N : Type*) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] where
  /-- The box. -/
  chart : OpenPartialHomeomorph (ℂ × ℝ) N
  smooth : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ chart chart.source
  smooth_symm : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ chart.symm chart.target
  /-- Its half height. -/
  width : ℝ
  width_pos : 0 < width
  box_subset : closedBall 0 1 ×ˢ Icc (-width) width ⊆ chart.source
  /-- The number of circles. -/
  numCircles : ℕ
  /-- The circles, as images of the unit circle. -/
  circle : Fin numCircles → ℂ ≃ₘ[ℝ] ℂ
  disjoint_circle : Pairwise (Disjoint on fun j => circle j '' sphere 0 1)
  circle_subset : ∀ j, circle j '' closedBall 0 1 ⊆ ball 0 1

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The set is vertical over the circles in `J` up to height `w`. -/
def CircleBox.IsVertical (C : CircleBox N) (Z : Set N) (J : Finset (Fin C.numCircles)) (w : ℝ) :
    Prop :=
  0 < w ∧ w ≤ C.width ∧ ∀ x ∈ closedBall (0 : ℂ) 1, ∀ z ∈ Icc (-w) w,
    C.chart (x, z) ∈ Z ↔ ∃ j ∈ J, x ∈ C.circle j '' sphere 0 1

/-- The image of the disc inside the circle `j`, in the middle disc of the box. -/
def CircleBox.disc (C : CircleBox N) (j : Fin C.numCircles) : Set N :=
  C.chart '' (C.circle j '' closedBall 0 1) ×ˢ {0}

end FurtherProofs.TightWeb
