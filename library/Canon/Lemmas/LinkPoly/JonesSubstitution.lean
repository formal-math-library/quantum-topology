/-
Substituting a unit of a commutative ring in the Jones polynomial.
-/
import Canon.Lemmas.LinkPoly.JonesInvariance
import Canon.Lemmas.LinkPoly.JonesSkein

/-!
# Values of the Jones polynomial at units

The Jones polynomial of an oriented diagram, with a unit `x` of a commutative ring substituted
for `t ^ (1 / 2)`, is the state sum `LinkPoly.jonesAt x`.

## Main results

* `LinkPoly.eval₂_jones_eq_jonesAt`: substituting a unit in the Jones polynomial gives the state
  sum at that unit.
* `LinkPoly.eval₂_jones_of_loops_eq_one`: the value `1` on a single simple closed curve.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- Substituting a unit `x` of a commutative ring for the variable `t ^ (1 / 2)` of the Jones
polynomial of an oriented diagram gives the Jones state sum at `x`. -/
theorem eval₂_jones_eq_jonesAt {S : Type*} [CommRing S] (x : Sˣ) (D : PD) (o : D.Orientation) :
    eval₂ (Int.castRingHom S) x (jones D o) = jonesAt x D o := by
  rw [jones, map_jonesAt]
  congr 1
  ext
  simp

/-- The Jones polynomial of a diagram without crossings, made of one simple closed curve, takes
the value `1` at every unit of every commutative ring. -/
theorem eval₂_jones_of_loops_eq_one {S : Type*} [CommRing S] (x : Sˣ) (D : PD)
    (o : D.Orientation) (h0 : D.numCrossings = 0) (h1 : D.loops = 1) :
    eval₂ (Int.castRingHom S) x (jones D o) = 1 := by
  rw [eval₂_jones_eq_jonesAt, jonesAt_of_crossingless x _ o h0, h1]
  exact pow_zero _

end LinkPoly
