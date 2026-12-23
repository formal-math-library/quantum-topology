import Canon.Bridge.Proofs.Manifold.SmoothOrientation

/-!
# The standard orientation of Euclidean space

The proofs orient `ℝⁿ` by `Canon.standardOrientation n`, a field of orientations of the tangent
spaces that is locally constant in the sense of positive frames.  The official orientation is
`Manifold.Orientation.euclidean n`.  Both give every tangent space the orientation of the standard
basis, so they agree at every point, and they correspond under the bijection of the two types of
orientations.

## Main results

* `Published2.Links.Manifold.standardOrientation_orient`: they agree at every point.
* `Published2.Links.Manifold.otherEquiv_euclidean`: they correspond under the bijection.
-/

open scoped Manifold

namespace Published2.Links.Manifold

/-- The orientation of `ℝⁿ` of the proofs and the official one orient every tangent space of `ℝⁿ`
in the same way, for every `n`. -/
theorem standardOrientation_orient (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (Canon.standardOrientation n).orient x = (_root_.Manifold.Orientation.euclidean n).toFun x := by
  rw [← _root_.Manifold.Orientation.toOther_euclidean]
  rfl

/-- The bijection between the official orientations of a manifold and those of the proofs, which
keeps the orientation of every tangent space, takes the official orientation of `ℝⁿ` to
`Canon.standardOrientation n`. -/
theorem otherEquiv_euclidean (n : ℕ) :
    _root_.Manifold.Orientation.otherEquiv (_root_.Manifold.Orientation.euclidean n) =
      Canon.standardOrientation n :=
  _root_.Manifold.Orientation.toOther_euclidean n

end Published2.Links.Manifold
