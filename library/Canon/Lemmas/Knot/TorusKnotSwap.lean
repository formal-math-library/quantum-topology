/-
The torus knots `T(p, q)` and `T(q, p)` of the 3-sphere are isotopic.
-/
import Canon.Knot.Torus
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SpherePlaneRotation

/-!
# Exchange of the two indices of a torus knot

The torus knot `T(p, q)` of `Knot.torusKnot` is the curve `t ↦ (e^{iqt}, e^{ipt}) / √2` in the
unit sphere of `ℂ² = ℝ⁴`.

* `Knot.coe_torusKnot`: the knot in polar coordinates.
* `Knot.torusKnot_isotopic_swap`: `T(p, q)` is isotopic to `T(q, p)`, by a rotation of `ℝ⁴` that
  exchanges the two complex coordinates.
-/

open Real
open scoped Manifold ContDiff EuclideanSpace

namespace Knot

/-- The torus knot `T(p, q)` in polar coordinates of `ℂ²`: both radii are `1/√2` and the angles at
the time `t` are `q t` and `p t`. -/
theorem coe_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) (t : ℝ) :
    (torusKnot p q h 0 t : EuclideanSpace ℝ (Fin 4)) =
      torusPoint (1 / √2) (1 / √2) (q * t) (p * t) := by
  show torusCurve p q 0 t = _
  simp [torusCurve, h]

/-- The torus knot `T(p, q)` is isotopic to `T(q, p)`: three rotations of `ℝ⁴` in coordinate
planes compose to the exchange `(z₁, z₂) ↦ (z₂, z₁)` of the complex coordinates, which carries the
first knot onto the second. -/
theorem torusKnot_isotopic_swap (p q : ℤ) (h : Int.gcd p q = 1) (h' : Int.gcd q p = 1) :
    (torusKnot p q h).IsotopicB (torusKnot q p h') := by
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have i1 := (torusKnot p q h).isotopic_rotate_coordRotation h02 (-(π / 2))
  have i2 := ((torusKnot p q h).rotate
    (InnerProductGeometry.coordRotation 0 2 h02 (-(π / 2)))).isotopic_rotate_coordRotation h13
    (-(π / 2))
  have i3 := (((torusKnot p q h).rotate
    (InnerProductGeometry.coordRotation 0 2 h02 (-(π / 2)))).rotate
    (InnerProductGeometry.coordRotation 1 3 h13 (-(π / 2)))).isotopic_rotate_coordRotation h23 π
  have e : (((torusKnot p q h).rotate
      (InnerProductGeometry.coordRotation 0 2 h02 (-(π / 2)))).rotate
      (InnerProductGeometry.coordRotation 1 3 h13 (-(π / 2)))).rotate
      (InnerProductGeometry.coordRotation 2 3 h23 π) = torusKnot q p h' := by
    refine Link.ext fun i t => Subtype.ext ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [Link.coe_rotate_apply, Link.coe_rotate_apply, Link.coe_rotate_apply, coe_torusKnot,
      coe_torusKnot]
    ext k
    simp only [InnerProductGeometry.coordRotation_apply]
    fin_cases k <;> simp
  rw [← e]
  exact (i1.trans i2).trans i3

end Knot
