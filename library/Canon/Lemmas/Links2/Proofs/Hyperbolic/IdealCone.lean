import Canon.Lemmas.Links2.Proofs.Hyperbolic.ConvexHull
import Canon.Published2.Hyperbolic.IdealCone

/-!
# Infinite cones over ideal polygons

`UpperHalfSpace.idealPolygonalCone α` is the hull of `∞` and of numbered points of the unit circle
with the angles `2 α k` between neighbours.  It is the official infinite cone over an ideal polygon.
-/

open Set
open scoped OnePoint

namespace Published2.Links.IdealCone

/-- **The infinite cones agree** for all numbers of vertices and all angles, under the identity of
the coordinates of the two upper half-spaces. -/
theorem image_idealPolygonalCone {n : ℕ} (α : Fin n → ℝ) :
    HyperbolicHull.toPair '' UpperHalfSpace.idealPolygonalCone α =
      Published2.Hyperbolic.idealCone α := by
  have h := HyperbolicHull.image_hyperbolicHull fun o : Option (Fin n) =>
    Sum.inr (o.elim ∞ fun k => (UpperHalfSpace.idealPolygonVertex α k : OnePoint ℂ))
  have hv (k : Fin n) : UpperHalfSpace.idealPolygonVertex α k =
      Circle.exp (2 * ∑ j with j < k, α j) := by
    rw [UpperHalfSpace.idealPolygonVertex, Circle.coe_exp,
      show Finset.univ.filter (· < k) = Finset.Iio k by ext; simp]
  refine Eq.trans ?_ (h.trans (congrArg Published2.Hyperbolic.hull ?_))
  · refine congrArg (fun x => HyperbolicHull.toPair '' UpperHalfSpace.hyperbolicHull x)
      (funext fun o => ?_)
    cases o <;> rfl
  · ext x
    simp [Option.exists, hv, eq_comm]

end Published2.Links.IdealCone
