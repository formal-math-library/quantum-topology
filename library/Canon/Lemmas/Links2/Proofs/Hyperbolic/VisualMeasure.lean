/-
The round measure on the sphere at infinity, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Hyperbolic.IdealSphere
import Canon.Lemmas.Links2.VisualMeasure
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.VisualMeasure

/-!
# The round measure on the sphere at infinity

`Canon.UpperHalfSpace3.visualMeasure` is the probability measure on the sphere at infinity of
hyperbolic 3-space that is seen from the point `(0, 1)` of the upper half-space.  Officially the
measure seen from a point of the hyperboloid, with total mass one, is the harmonic measure
`Published2.VisualMeasure.harmonicMeasure`.  The point `(0, 1)` is the point `(1, 0, 0, 0)` of the
hyperboloid, and the two measures agree there.

## Main result

* `Published2.Links.VisualMeasure.map_visualMeasure`: the identification of the two spheres at
  infinity carries one measure to the other.
-/

open MeasureTheory

namespace Published2.Links.VisualMeasure

open Published2.VisualMeasure Published2.Links.IdealSphere

/-- The points of the two spheres at infinity over one point of the boundary plane agree. -/
theorem sphereHomeomorph_ofBase (w : ℂ) :
    sphereHomeomorph (Canon.UpperHalfSpace3.IdealSphere.ofBase w) = boundaryPoint w := by
  have h : 1 + Complex.normSq w ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg w)).ne'
  refine Subtype.ext ?_
  rw [coe_sphereHomeomorph, Canon.UpperHalfSpace3.IdealSphere.coe_ofBase, toMinkowski_apply,
    coe_boundaryPoint, add_comm (Complex.normSq w) 1]
  ext i
  fin_cases i <;> simp <;> field_simp
  ring

/-- **The round measure is the harmonic measure** at the point `(1, 0, 0, 0)` of the hyperboloid,
with the two spheres at infinity identified. -/
theorem map_visualMeasure :
    Canon.UpperHalfSpace3.visualMeasure.map sphereHomeomorph =
      harmonicMeasure (Pi.single 0 1 : Fin 4 → ℝ) := by
  rw [harmonicMeasure_single, Canon.UpperHalfSpace3.visualMeasure, Measure.map_map
    sphereHomeomorph.measurable Canon.UpperHalfSpace3.IdealSphere.continuous_ofBase.measurable]
  refine congrArg₂ Measure.map (funext sphereHomeomorph_ofBase) ?_
  simp only [one_div, add_comm]

end Published2.Links.VisualMeasure
