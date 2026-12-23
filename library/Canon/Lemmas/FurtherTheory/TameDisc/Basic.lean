/-
Discs in the ball: tame discs, their rims, cones over curves on the sphere.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tame discs in the ball

A disc in the closed unit ball of space is tame if it is the image of the flat disc under a
homeomorphism of the ball.  Its rim is a curve on the sphere.

## Main definitions

* `FurtherTheory.TameDisc.IsTame`: tame discs.
* `FurtherTheory.TameDisc.rim`: the part of a set on the sphere.
* `FurtherTheory.TameDisc.cone`: the cone from the centre over a part of the sphere.
-/

open Metric Set

namespace FurtherTheory.TameDisc

/-- The closed unit ball of space. -/
abbrev Ball : Type := closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The unit sphere of space. -/
abbrev Sphere : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A point of the sphere, as a point of the ball. -/
def ofSphere (y : Sphere) : Ball := ⟨y, sphere_subset_closedBall y.2⟩

/-- A **tame disc** is the image of the flat disc under a homeomorphism of the ball. -/
def IsTame (D : Set Ball) : Prop := ∃ h : Ball ≃ₜ Ball, h '' {x | x.1 2 = 0} = D

/-- The **rim** of a disc: the part on the sphere. -/
def rim (D : Set Ball) : Set Sphere := ofSphere ⁻¹' D

/-- The **cone** from the centre of the ball over a part of the sphere. -/
def cone (c : Set Sphere) : Set Ball := {x | ∃ t ∈ Icc (0 : ℝ) 1, ∃ y ∈ c, x.1 = t • y.1}

theorem coe_ofSphere (y : Sphere) : (ofSphere y).1 = y.1 := rfl

theorem norm_ofSphere (y : Sphere) : ‖(ofSphere y).1‖ = 1 := mem_sphere_zero_iff_norm.1 y.2

theorem isEmbedding_ofSphere : Topology.IsEmbedding ofSphere :=
  Topology.IsEmbedding.inclusion sphere_subset_closedBall

theorem ofSphere_injective : Function.Injective ofSphere := isEmbedding_ofSphere.injective

/-- The sphere is the set of points of norm one. -/
theorem range_ofSphere : range ofSphere = {x : Ball | ‖x.1‖ = 1} := by
  ext x
  exact ⟨fun ⟨y, hy⟩ => hy ▸ norm_ofSphere y, fun hx =>
    ⟨⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩, rfl⟩⟩

end FurtherTheory.TameDisc
