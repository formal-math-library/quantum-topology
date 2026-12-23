/-
The example diagrams of genus one and the official standard diagrams.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.GenusOneDiagrams
import Canon.Published2.GenusOneDiagram

/-!
# Pointed diagrams of genus one

The three example diagrams on the torus are the official standard diagrams of genus one, for the
circles and the basepoints that the examples fix.

## Main results

* `Published2.Links.GenusOneDiagram.crossDiagram_eq`: the diagram with one crossing.
* `Published2.Links.GenusOneDiagram.parallelDiagram_eq`: the diagram with parallel circles.
* `Published2.Links.GenusOneDiagram.bigonDiagram_eq`: the diagram with two bigons.
-/

open FloerAnalysis GenusOneDiagrams HeegaardFloer TorusCross
open scoped Real

namespace Published2.Links.GenusOneDiagram

/-- The basepoint of the diagrams with one crossing is off the meridian at `π`. -/
theorem exp_neg_pi_div_two_ne : Circle.exp (-(π / 2)) ≠ Circle.exp π := fun h => by
  have h' := congrArg (fun u : Circle => (u : ℂ).im) h
  simp [Circle.coe_exp] at h'

/-- The diagram with the longitude at the angle `a` is a diagram of the three-sphere. -/
theorem crossDiagram_eq (a : ℝ) (ha : Circle.exp a ≠ 1) :
    crossDiagram a ha = Published2.GenusOneDiagram.sphere (Circle.exp a) (Circle.exp π)
      (AngleTorus.mk 1 (Circle.exp (-(π / 2)))) ha.symm exp_neg_pi_div_two_ne :=
  rfl

/-- The diagram with the longitudes at the angles `0` and `π`. -/
theorem parallelDiagram_eq :
    parallelDiagram = Published2.GenusOneDiagram.parallel 1 (Circle.exp π) secondPoint
      exp_pi_ne_one.symm secondPoint_ne_one secondPoint_ne_exp_pi :=
  rfl

/-- The isotopy from `x = 0` to `x = sin y` fixes the points of height zero, so it does not cross
the basepoint `(π / 2, 0)`. -/
theorem secondPoint_ne_exp (t : ℝ) :
    secondPoint.1 ≠ Circle.exp (t * (secondPoint.2 : ℂ).im) := by
  have h : (secondPoint.2 : ℂ).im = 0 := by simp [secondPoint, AngleTorus.mk]
  rw [h, mul_zero, Circle.exp_zero]
  exact secondPoint_ne_one

/-- The diagram with the circles `x = 0` and `x = sin y`. -/
theorem bigonDiagram_eq :
    bigonDiagram = Published2.GenusOneDiagram.bigon secondPoint fun t _ => secondPoint_ne_exp t :=
  rfl

end Published2.Links.GenusOneDiagram
