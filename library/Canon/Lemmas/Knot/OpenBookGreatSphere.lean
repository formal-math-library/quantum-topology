/-
A closed surface through the unknot of the three-sphere that is not a Seifert surface of it.
-/
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.OpenBookCharts
import Canon.Lemmas.Knot.OpenBookUnknot

/-!
# The great two-sphere through the unknot is not a Seifert surface

The great two-sphere `x₃ = 0` of the three-sphere contains the unknot
`t ↦ (cos t, sin t, 0, 0)`; it is the union of two opposite pages of the open book.  It is a
smooth surface without boundary, so the unknot is not its boundary.  This file contains lemmas
only:

* `Knot.not_isSurfaceWithEdgeAt_greatSphere`: at no point of the unknot is the sphere a smooth
  surface with boundary curve the unknot;
* `Knot.not_isSeifertSurface_greatSphere`: the sphere is not a Seifert surface of the unknot.
-/

open scoped Manifold ContDiff
open Metric

namespace Knot

/-- The great two-sphere `x₃ = 0` of the three-sphere contains the axis `x₂ = x₃ = 0` but is not
a smooth surface with boundary curve the axis at any point of the axis. -/
theorem not_isSurfaceWithEdgeAt_greatSphere {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : p ∈ OpenBook.axis) :
    ¬ IsSurfaceWithEdgeAt {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} OpenBook.axis p :=
  OpenBook.not_exists_chart_greatSphere_halfPlane hp

/-- The great two-sphere `x₃ = 0` of the three-sphere, a closed surface that contains the unknot,
is not a Seifert surface of the unknot. -/
theorem not_isSeifertSurface_greatSphere :
    ¬ IsSeifertSurface Knot.unknot.toSphere
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} := by
  intro h
  obtain ⟨p, hp⟩ := carrier_nonempty Knot.unknot.toSphere
  have h3 := h.2.2 p hp
  rw [OpenBook.carrier_unknot_toSphere] at h3 hp
  exact not_isSurfaceWithEdgeAt_greatSphere hp h3

end Knot
