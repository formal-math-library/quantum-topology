/-
The Milnor fibration of the trefoil: the trefoil is a fibred knot of genus one.
-/
import Canon.Knot.Fibred
import Canon.Knot.Torus
import Canon.Lemmas.Knot.SeifertDisc
import Canon.Lemmas.Knot.TorusKnotFibration
import Canon.Lemmas.Knot.TrefoilFibreType

/-!
# The Milnor fibration of the trefoil

The three-sphere is the unit sphere of `ℝ⁴ = ℂ²`, with the complex coordinates `z₁`, `z₂` of
`Knot.OpenBook`; put `Z₁ = √2 z₁`, `Z₂ = √2 z₂` and `f = Z₁³ - Z₂²` (`Knot.Milnor.poly 3 2`).
The zero set of `f` on the sphere is the torus knot `T(3, 2)`, the trefoil, and the closed Milnor
fibre over a point `θ` of the circle (`Knot.Milnor.closedFibre 3 2 θ`) is the set where `f` is a
non-negative multiple of `θ`.  It is the case `(3, 2)` of `Canon.Lemmas.Knot.TorusKnotFibration`:
the closed Milnor fibres are tori with one boundary circle
(`Knot.Milnor.isOfType_closedFibre`), so they are Seifert surfaces of genus one of the trefoil
and fibre surfaces of a fibration of its complement, and the trefoil is a fibred knot of genus
one.

* `Knot.TrefoilFibre.carrier_torusKnot_three_two`: the image of `Knot.torusKnot 3 2` is the zero
  set of `f`;
* `Knot.TrefoilFibre.isSeifertSurface_closedFibre`,
  `Knot.TrefoilFibre.isFibred_torusKnot_three_two`,
  `Knot.TrefoilFibre.isFibreSurface_closedFibre`,
  `Knot.TrefoilFibre.genus_torusKnot_three_two`: the conclusions.
-/

open scoped Manifold
open Knot.Milnor

noncomputable section

namespace Knot.TrefoilFibre

/-- **The trefoil is the zero set of `z₁³ - z₂²`.**  The image of the torus knot `T(3, 2)` in the
three-sphere is the set of the points where `z₁³ = z₂²`, in the complex coordinates scaled by
`√2`. -/
theorem carrier_torusKnot_three_two (h : Int.gcd 3 2 = 1) :
    (Knot.torusKnot 3 2 h).carrier = zeroSet 3 2 :=
  carrier_torusKnot (p := 3) (q := 2) (by norm_num) h

/-- **Every closed Milnor fibre is a Seifert surface of the trefoil**: a torus with one boundary
circle, smoothly embedded in the three-sphere, whose boundary is the trefoil. -/
theorem isSeifertSurface_closedFibre (h : Int.gcd 3 2 = 1) (θ : Circle) :
    IsSeifertSurface (Knot.torusKnot 3 2 h) (closedFibre 3 2 θ) :=
  Milnor.isSeifertSurface_closedFibre (p := 3) (q := 2) (by norm_num) (by norm_num) h
    (isOfType_closedFibre θ)

/-- **The genus of the trefoil `T(3, 2)` of the three-sphere is one**: a closed Milnor fibre is a
Seifert surface of genus one, and the trefoil is not the unknot, so it bounds no disc. -/
theorem genus_torusKnot_three_two (h : Int.gcd 3 2 = 1) :
    Knot.genus (Knot.torusKnot 3 2 h) = 1 :=
  le_antisymm (genus_le (isSeifertSurface_closedFibre h 1) (isOfType_closedFibre 1))
    (one_le_genus_torusKnot_three_two h (isSeifertSurface_closedFibre h 1))

/-- **The trefoil is fibred**: the Milnor map `(z₁³ - z₂²) / |z₁³ - z₂²|` is a fibration of its
complement by Seifert surfaces. -/
theorem isFibred_torusKnot_three_two (h : Int.gcd 3 2 = 1) : IsFibred (Knot.torusKnot 3 2 h) :=
  isFibred_torusKnot (p := 3) (q := 2) (by norm_num) (by norm_num) h (isOfType_closedFibre 1)

/-- **The closed Milnor fibres are fibre surfaces of the trefoil.** -/
theorem isFibreSurface_closedFibre (h : Int.gcd 3 2 = 1) (θ : Circle) :
    IsFibreSurface (Knot.torusKnot 3 2 h) (closedFibre 3 2 θ) :=
  Milnor.isFibreSurface_closedFibre (p := 3) (q := 2) (by norm_num) (by norm_num) h
    (isOfType_closedFibre 1) θ

end Knot.TrefoilFibre
