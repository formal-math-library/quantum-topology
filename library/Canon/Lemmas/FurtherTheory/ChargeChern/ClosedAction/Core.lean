/-
The action of first homology on the Euler structures of a three-manifold without boundary.
-/
import Canon.EulerStructure.ChargeChernClass
import Canon.Lemmas.FurtherTheory.ChargeChern.TubeCoordinates.Core

/-!
# Solid tori as tubes of knots

* `FurtherTheory.IsEulerChernClass.isSolidTorus_tube`: a tube of a knot is a solid torus.
* `FurtherTheory.IsEulerChernClass.IsSolidTorus.exists_tube`: every solid torus is a tube of a knot.
* `FurtherTheory.IsEulerChernClass.isTwist_tube_iff`: the twists along a knot with a tube agree.
-/

universe u

open scoped Manifold ContDiff
open Set Metric AlgebraicTopology SmoothEulerStructure Manifold3.IsChargeStructure

noncomputable section

namespace FurtherTheory

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {l : Knot.Link (𝓡 3) M 1} {V : ℝ × ℂ → M}
  {u v : ∀ x : M, TangentSpace (𝓡 3) x}

namespace IsEulerChernClass

/-- A tube of a knot is a solid torus. -/
theorem isSolidTorus_tube (T : Knot.Tube l) : IsSolidTorus (𝓡 3) (T 0) :=
  ChargeChern.coordinates_of_tube T

/-- Every solid torus is a tube of a knot. -/
theorem IsSolidTorus.exists_tube [T2Space M] (hV : IsSolidTorus (𝓡 3) V) :
    ∃ (l : Knot.Link (𝓡 3) M 1) (T : Knot.Tube l), T 0 = V :=
  ChargeChern.exists_tube_of_coordinates hV.1 hV.2

/-- The twists along a knot with a tube agree. -/
theorem isTwist_tube_iff (T : Knot.Tube l) : IsTwist (T 0) u v ↔ IsTwistOn univ T u v := by
  rw [ChargeChern.isTwistOn_univ_iff]
  exact and_iff_right (isSolidTorus_tube T)

end IsEulerChernClass

end FurtherTheory
