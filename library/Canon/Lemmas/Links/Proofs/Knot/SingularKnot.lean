import Canon.Lemmas.SharedLemmasB.Proofs.SingularKnot

/-!
# The double points of a singular knot

A `Canon.SingularKnot` is a closed curve `ℝ → ℝ³` of period one and a `SingularKnot` is a map of
the unit circle.  The change of parameter `t ↦ e^{2πit}` is a bijection between the two, and
under it the double points are the same points of `ℝ³`.

## Main definitions

* `Published.Links.SingularKnot.equiv`: the bijection between the two kinds of singular knots.

## Main statements

* `Published.Links.SingularKnot.doublePoints`: singular knots that correspond have the same
  double points.
* `Published.Links.SingularKnot.doublePoints_of_eq`: the same for any two singular knots with
  `S t = K (e^{2πit})`.
-/

noncomputable section

open Real

namespace Published.Links.SingularKnot

/-- The bijection between the singular knots given by curves of period one and those given by
maps of the circle: the curve `S` corresponds to the map `e^{2πit} ↦ S t`. -/
def equiv : Canon.SingularKnot ≃ _root_.SingularKnot where
  toFun S := (SharedLemmasB.existsUnique_circle_singularKnot S).choose
  invFun K := (SharedLemmasB.existsUnique_periodOne_singularKnot K).choose
  left_inv S := ((SharedLemmasB.existsUnique_periodOne_singularKnot _).choose_spec.2 S
    (SharedLemmasB.existsUnique_circle_singularKnot S).choose_spec.1).symm
  right_inv K := ((SharedLemmasB.existsUnique_circle_singularKnot _).choose_spec.2 K
    (SharedLemmasB.existsUnique_periodOne_singularKnot K).choose_spec.1).symm

/-- The map of the circle of a curve of period one, at the point `e^{2πit}`. -/
theorem equiv_toFun_exp (S : Canon.SingularKnot) (t : ℝ) :
    (equiv S).toFun (Circle.exp (2 * π * t)) = S.toFun t :=
  ((SharedLemmasB.existsUnique_circle_singularKnot S).choose_spec.1 t).symm

/-- The curve of period one of a map of the circle. -/
theorem equiv_symm_toFun (K : _root_.SingularKnot) (t : ℝ) :
    (equiv.symm K).toFun t = K.toFun (Circle.exp (2 * π * t)) :=
  (SharedLemmasB.existsUnique_periodOne_singularKnot K).choose_spec.1 t

/-- If `S` is a closed curve of period one and `K` a map of the circle with `S t = K (e^{2πit})`,
then the two singular knots have the same double points. -/
theorem doublePoints_of_eq {S : Canon.SingularKnot} {K : _root_.SingularKnot}
    (h : ∀ t, S.toFun t = K.toFun (Circle.exp (2 * π * t))) :
    (S.doublePoints : Set (EuclideanSpace ℝ (Fin 3))) = K.doublePoints :=
  Set.ext (SharedLemmasB.mem_doublePoints_iff_of_periodOne h)

/-- **The double points agree.**  The finite set `Canon.SingularKnot.doublePoints` of a closed
curve of period one is the set `SingularKnot.doublePoints` of the map of the circle that
corresponds to it. -/
theorem doublePoints (S : Canon.SingularKnot) :
    (S.doublePoints : Set (EuclideanSpace ℝ (Fin 3))) = (equiv S).doublePoints :=
  doublePoints_of_eq fun t => (equiv_toFun_exp S t).symm

/-- The number of double points of a closed curve of period one is the cardinality of the set of
double points of its map of the circle. -/
theorem numDoublePoints (S : Canon.SingularKnot) :
    S.numDoublePoints = (equiv S).doublePoints.ncard := by
  rw [← doublePoints, Set.ncard_coe_finset]
  rfl

end Published.Links.SingularKnot
