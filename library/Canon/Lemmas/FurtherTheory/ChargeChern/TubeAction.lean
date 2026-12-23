/-
A tube is a solid torus.
-/
import Canon.EulerStructure.ChargeChernClass
import Canon.Lemmas.FurtherTheory.ChargeChern.TubeTorus

/-!
# A tube is a solid torus

Twists along the tube of a knot are twists along a solid torus.

* `FurtherTheory.IsEulerChernClass.isSolidTorus_tube`: the tube is a solid torus.
* `FurtherTheory.IsEulerChernClass.isTwist_tube_iff`: the twists along it.
-/

universe u

open scoped Manifold ContDiff
open Set Manifold3.IsChargeStructure

namespace FurtherTheory

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {l : Knot.Link (𝓡 3) M 1} {V : ℝ × ℂ → M}
  {u v : ∀ x : M, TangentSpace (𝓡 3) x}

namespace IsEulerChernClass

/-- A tube of a knot is a solid torus. -/
theorem isSolidTorus_tube (T : Knot.Tube l) : IsSolidTorus (𝓡 3) (T 0) :=
  ChargeChern.coordinates_of_tube T

/-- The twists along a knot with a tube agree. -/
theorem isTwist_tube_iff (T : Knot.Tube l) : IsTwist (T 0) u v ↔ IsTwistOn univ T u v := by
  rw [ChargeChern.isTwistOn_univ_iff]
  exact and_iff_right (isSolidTorus_tube T)

end IsEulerChernClass

end FurtherTheory
