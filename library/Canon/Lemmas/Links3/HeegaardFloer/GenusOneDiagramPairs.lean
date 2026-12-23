/-
The standard diagrams of genus one of lens spaces and of `S¹ × S²` beside those of the three-sphere.
-/
import Canon.Published2.GenusOneDiagram
import Canon.Published3.HeegaardFloer.GenusOneDiagrams

/-!
# The standard diagrams of genus one agree

* `Published3.lensDiagram_one_zero`: the standard diagram of a lens space for `p = 1` and `q = 0`
  is the one of the three-sphere.
* `Published3.circleSphereDiagram_eq_bigon`: the two diagrams of `S¹ × S²` with two bigons are one.
-/

open scoped Real
open HeegaardFloer FloerAnalysis FloerAnalysis.GenusOneDiagrams

namespace Published3

/-- The standard diagram of the lens space with `p = 1` and `q = 0` is the diagram of the
three-sphere whose circles are `S¹ × {1}` and `{1} × S¹`. -/
theorem lensDiagram_one_zero : lensDiagram 1 0 one_ne_zero isCoprime_one_left =
    Published2.GenusOneDiagram.sphere 1 1 (AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp π))
      secondPoint_ne_one exp_pi_ne_one := by
  unfold lensDiagram Published2.GenusOneDiagram.sphere
  congr 1 <;> simp

/-- The diagram of `S¹ × S²` with a circle and an isotopic translate of it is the one with the
circles `x = 0` and `x = sin y`. -/
theorem circleSphereDiagram_eq_bigon :
    circleSphereDiagram = Published2.GenusOneDiagram.bigon secondPoint fun t _ => by
      simpa [secondPoint, AngleTorus.mk] using secondPoint_ne_one :=
  rfl

end Published3
