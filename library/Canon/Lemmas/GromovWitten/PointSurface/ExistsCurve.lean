/-
Every nodal Riemann surface is that of the complex points of a curve.
-/
import Canon.Lemmas.GromovWitten.PointSurface.GluedCurve
import Canon.Lemmas.GromovWitten.PointSurface.RegularBranches
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.AxesOfBranches

/-!
# Nodal Riemann surfaces are curves

The curve of a nodal Riemann surface is proper and has at most nodes: at each of its points it has a
chart to the union of two axes.

## Main results

* `GromovWitten.exists_curve`: every nodal Riemann surface is that of the complex points of a curve.
-/

open CategoryTheory AlgebraicGeometry StableMappingClass.Moduli FurtherNotions.StableMap

namespace GromovWitten

variable {n : ℕ}

/-- The curve of a nodal Riemann surface has at most nodes. -/
theorem LineCoordinate.hasAxesChart {N : NodalCurve n} (c : LineCoordinate N) (x : c.curve.left) :
    HasAxesChart c.curve.hom x := by
  let p : c.gluing.glued ⟶ Spec (.of ℂ) := c.curve.hom
  have : LocallyOfFiniteType p := inferInstanceAs (LocallyOfFiniteType c.curve.hom)
  exact hasAxesChart_of_forall_isClosed (p := p)
    (fun _ hy => hasAxesChart_of_hasBranches (c.hasBranches hy) hy) x

/-- **Every nodal Riemann surface is the surface of the complex points of a curve** that is proper
and has at most nodes. -/
theorem exists_curve (N : NodalCurve n) : ∃ (X : Over (Spec (CommRingCat.of ℂ)))
    (q : N.carrier → analyticPoints X), IsProper X.hom ∧ (∀ x, HasAxesChart X.hom x) ∧
      IsPointSurface N q := by
  obtain ⟨c⟩ := nonempty_lineCoordinate N
  exact ⟨c.curve, c.point, inferInstance, c.hasAxesChart, c.isPointSurface⟩

end GromovWitten
