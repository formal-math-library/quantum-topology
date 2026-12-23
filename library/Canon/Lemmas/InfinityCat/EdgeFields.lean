import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# The simplex of an edge

The `1`-simplex of an edge that is built or transported, as equations. Named in a proof they spare
the comparison of the end points of the two edges.
-/

universe u

open Simplicial

namespace InfinityCat

variable {X : SSet.{u}} {x y : X _⦋0⦌}

/-- The simplex of an edge that is given by a simplex. -/
theorem edgeSimplex_mk (a : X _⦋1⦌) (h : X.δ 1 a = x) (h' : X.δ 0 a = y) :
    (SSet.Edge.mk a h h').edge = a :=
  rfl

/-- The simplex of an edge whose ends are replaced by equal ones. -/
theorem edgeSimplex_ofEq {x' y' : X _⦋0⦌} (e : SSet.Edge x y) (h : x = x') (h' : y = y') :
    (e.ofEq h h').edge = e.edge :=
  rfl

end InfinityCat
