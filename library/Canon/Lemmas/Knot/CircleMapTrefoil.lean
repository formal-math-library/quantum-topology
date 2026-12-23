/-
The trefoil, as a map of the circle, is knotted.
-/
import Canon.Lemmas.Knot.CircleMap
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# The trefoil as a map of the circle is knotted

The trefoil `ParametrizedKnot.trefoil` is not isotopic to the round circle
`ParametrizedKnot.standardCircle`, and the two have distinct classes in the quotient of the
oriented knots by isotopy.  This is the statement `Knot.not_isotopic_leftTrefoil_unknot` for
periodic curves, carried over by the dictionary of `Canon.Lemmas.Knot.CircleMap`.
-/

open scoped Manifold

namespace ParametrizedKnot

/-- The trefoil is not isotopic to the round circle. -/
theorem not_isotopic_trefoil_standardCircle : ¬trefoil.Isotopic standardCircle := by
  rw [← Knot.toParametrizedKnot_leftTrefoil, ← Knot.toParametrizedKnot_unknot,
    Knot.Link.toParametrizedKnot_isotopic_iff]
  exact Knot.not_isotopic_leftTrefoil_unknot

end ParametrizedKnot

namespace OrientedKnot

/-- The trefoil and the round circle have distinct isotopy classes. -/
theorem quot_mk_trefoil_ne_quot_mk_standardCircle :
    Quot.mk OrientedKnot.Isotopic (Quot.mk (ParametrizedKnot.Reparam 1) ParametrizedKnot.trefoil) ≠
      Quot.mk OrientedKnot.Isotopic
        (Quot.mk (ParametrizedKnot.Reparam 1) ParametrizedKnot.standardCircle) :=
  fun h => ParametrizedKnot.not_isotopic_trefoil_standardCircle (quot_mk_eq_iff.1 h)

end OrientedKnot
