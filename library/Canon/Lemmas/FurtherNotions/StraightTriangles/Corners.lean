/-
The corners and the directions of the straight triangles of the torus.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CornerClasses
import Canon.Lemmas.FloerAnalysis.Triangle.ScaledTriangle
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.ThinIndex

/-!
# Corners of straight triangles

The three straight circles of the torus meet pairwise in one point: these are the corners of all
triangles between them.  In the charts inverse to the projection of the plane the circles have
constant directions.

## Main definitions and results

* `FurtherNotions.StraightTriangles.firstCorner`, and likewise `middleCorner` and `lastCorner`: the
  three crossings.
* `FurtherNotions.StraightTriangles.chartVelocity_planeChart`: the directions.
-/

open scoped Real
open Set Complex HeegaardFloer HeegaardFloer.AngleTorus HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.ScaledTriangle FloerAnalysis.TorusTriple FloerAnalysis.TriangleModel
open FurtherProofs.NeckTriangles (planeChart)

noncomputable section

namespace FurtherNotions.StraightTriangles

/-- The crossing of the first two circles. -/
abbrev firstCorner : ↥(torus (range ∘ curveA) ∩ torus (range ∘ curveB)) :=
  ⟨torusPt 0, (corners_mem (scaledClass 0)).1⟩

/-- The crossing of the last two circles. -/
abbrev middleCorner : ↥(torus (range ∘ curveB) ∩ torus (range ∘ curveC)) :=
  ⟨torusPt (π * I), (corners_mem (scaledClass 0)).2.1⟩

/-- The crossing of the first circle and the last one. -/
abbrev lastCorner : ↥(torus (range ∘ curveA) ∩ torus (range ∘ curveC)) :=
  ⟨torusPt π, (corners_mem (scaledClass 0)).2.2⟩

/-- The direction of the `i`-th circle in the chart at one of its points. -/
theorem chartVelocity_planeChart (i : Fin 3) {s : Circle} {w : ℂ} (h : curve i s = proj w) :
    chartVelocity (planeChart w) (curve i) s = ![I, 1, 1 - I] i := by
  rw [← velocity_curve i s, velocity, h]
  exact deriv_add_const w

end FurtherNotions.StraightTriangles
