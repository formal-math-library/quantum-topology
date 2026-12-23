/-
The Jones polynomial is an invariant of oriented links.
-/
import Canon.LinkPoly.Jones
import Canon.Lemmas.LinkPoly.JonesMoves

/-!
# The Jones polynomial is an invariant of oriented links

The Jones polynomial `LinkPoly.jones` of an oriented diagram, and its values `LinkPoly.jonesAt`
at the units of commutative rings, are unchanged by relabellings and by the oriented Reidemeister
moves; the polynomial of a single simple closed curve is `1`; and the polynomial does not change
when every component is reversed.  These are the statements of
`Canon.Lemmas.LinkPoly.JonesMoves`, where the state sum is written out, for the named
polynomial.

## Main results

* `LinkPoly.jones_eq_of_orientedReidemeisterEquivalent`: invariance under oriented Reidemeister
  moves, for all codes, planar or not;
* `LinkPoly.jones_of_crossingless`, `LinkPoly.jones_of_crossingless_of_loops_eq_one`: the values
  on the diagrams without crossings;
* `LinkPoly.jones_eq_of_out_eq_not`: reversing every component.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

variable {R : Type*} [CommRing R] {X Y : Σ D : PD, D.Orientation}

/-- The values of the Jones polynomial at a unit of a commutative ring agree on two oriented
diagrams that differ by a relabelling carrying the directions. -/
theorem jonesAt_eq_of_isoCarrying (x : Rˣ) (h : PD.IsoCarrying X.1 Y.1 X.2.out Y.2.out) :
    jonesAt x X.1 X.2 = jonesAt x Y.1 Y.2 :=
  jonesSum_eq_of_isoCarrying x h

/-- The values of the Jones polynomial at a unit of a commutative ring agree on two oriented
diagrams that differ by one oriented Reidemeister move. -/
theorem jonesAt_eq_of_isOrientedMove (x : Rˣ)
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} (h : PD.IsOrientedMove τ X Y) :
    jonesAt x X.1 X.2 = jonesAt x Y.1 Y.2 :=
  jonesSum_eq_of_isOrientedMove x h

/-- The values of the Jones polynomial at a unit of a commutative ring agree on two oriented
diagrams that are related by relabellings and oriented Reidemeister moves. -/
theorem jonesAt_eq_of_orientedReidemeisterEquivalent (x : Rˣ)
    {S : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)}
    (h : PD.OrientedReidemeisterEquivalent S X Y) : jonesAt x X.1 X.2 = jonesAt x Y.1 Y.2 :=
  jonesSum_eq_of_orientedReidemeisterEquivalent x h

/-- The Jones polynomial is unchanged by one oriented Reidemeister move. -/
theorem jones_eq_of_isOrientedMove {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    (h : PD.IsOrientedMove τ X Y) : jones X.1 X.2 = jones Y.1 Y.2 :=
  jonesAt_eq_of_isOrientedMove _ h

/-- **The Jones polynomial is an invariant of oriented links.**  Two oriented diagrams that are
related by a finite sequence of relabellings and oriented Reidemeister moves have the same Jones
polynomial. -/
theorem jones_eq_of_orientedReidemeisterEquivalent
    {S : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)}
    (h : PD.OrientedReidemeisterEquivalent S X Y) : jones X.1 X.2 = jones Y.1 Y.2 :=
  jonesAt_eq_of_orientedReidemeisterEquivalent _ h

/-- The value of the Jones polynomial of a diagram without crossings, made of `k` simple closed
curves, at a unit `x` of a commutative ring is `(-x - x⁻¹) ^ (k - 1)`. -/
theorem jonesAt_of_crossingless (x : Rˣ) (D : PD) (o : D.Orientation) (h0 : D.numCrossings = 0) :
    jonesAt x D o = (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D.loops - 1) :=
  jonesSum_of_crossingless x D o h0

/-- The Jones polynomial of a diagram without crossings, made of `k` simple closed curves, is
`(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ (k - 1)`. -/
theorem jones_of_crossingless (D : PD) (o : D.Orientation) (h0 : D.numCrossings = 0) :
    jones D o = (-T 1 - T (-1)) ^ (D.loops - 1) := by
  have h := jonesAt_of_crossingless (isUnit_T (R := ℤ) 1).unit D o h0
  rw [unit_T_inv] at h
  exact h

/-- **The Jones polynomial of the unknot is `1`**: a diagram without crossings that is a single
simple closed curve has Jones polynomial `1`, for either direction of the curve. -/
theorem jones_of_crossingless_of_loops_eq_one (D : PD) (o : D.Orientation)
    (h0 : D.numCrossings = 0) (h1 : D.loops = 1) : jones D o = 1 :=
  jonesSum_of_crossingless_of_loops_eq_one _ D o h0 h1

/-- The values of the Jones polynomial do not change when every component is reversed. -/
theorem jonesAt_eq_of_out_eq_not (x : Rˣ) (D : PD) (o o' : D.Orientation)
    (h : ∀ d, o'.out d = !o.out d) : jonesAt x D o' = jonesAt x D o :=
  jonesSum_eq_of_out_eq_not x D o o' h

/-- The Jones polynomial does not change when every component is reversed. -/
theorem jones_eq_of_out_eq_not (D : PD) (o o' : D.Orientation) (h : ∀ d, o'.out d = !o.out d) :
    jones D o' = jones D o :=
  jonesAt_eq_of_out_eq_not _ D o o' h

end LinkPoly
