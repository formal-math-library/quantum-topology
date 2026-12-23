/-
Angles of triangles and centres of finite sets of points, in the proofs on hyperbolic polyhedra.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.AngleSum
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Centre
import Canon.Published3.Hyperbolic.CentreOfMass
import Canon.Published3.Hyperbolic.Triangle

/-!
# Angles and centres in hyperbolic 3-space

The proofs on hyperbolic polyhedra use the angle of a triangle on three labelled points, and the
normalised sum of finitely many points of the hyperboloid.  These are the official angle
`Published3.HyperbolicTriangle.angle` and the official centre of mass
`Published3.KleinModel.centreOfMass`.

## Main results

* `Published3.Links.PolyhedronCentre.cornerAngle_eq`
* `Published3.Links.PolyhedronCentre.klein_centre_eq`
-/

namespace Published3.Links.PolyhedronCentre

open LowDimensionalTopology
open _root_.Hyperbolic (UpperHalfSpace)
open _root_.Hyperbolic.UpperHalfSpace (toHyperboloid)

/-- **Angles.**  The angle at `x` of the triangle on three points with the labels `x`, `b`, `c` is
the official angle between the sides from `x` to `b` and from `x` to `c`. -/
theorem cornerAngle_eq {α : Type*} [DecidableEq α] (v : α → UpperHalfSpace) {x b c : α}
    (hxb : x ≠ b) (hxc : x ≠ c) (hbc : b ≠ c) :
    Polyhedron.cornerAngle v x {x, b, c} =
      HyperbolicTriangle.angle (dist (v x) (v b)) (dist (v x) (v c)) (dist (v b) (v c)) :=
  Polyhedron.cornerAngle_triple v hxb hxc hbc

/-- The weight of a point in the official centre of mass is its first coordinate on the
hyperboloid. -/
theorem weight_klein (x : UpperHalfSpace) : (√(1 - ‖klein x‖ ^ 2))⁻¹ = toHyperboloid x 0 := by
  rw [norm_klein_sq, sub_sub_cancel, one_div, ← inv_pow,
    Real.sqrt_sq (inv_nonneg.2 (UpperHalfSpace.toHyperboloid_zero_pos x).le), inv_inv]

/-- **Centres.**  In the projective model the centre of finitely many points is their official
centre of mass. -/
theorem klein_centre_eq (s : Finset UpperHalfSpace) :
    klein (Polyhedron.centre s) = KleinModel.centreOfMass (s.map ⟨klein, klein_injective⟩) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have h : ∃ x, klein x = 0 := exists_klein_eq (by simp)
    simpa [Polyhedron.centre, KleinModel.centreOfMass, Finset.centerMass] using
      Function.invFun_eq h
  · rw [Polyhedron.klein_centre hs]
    simp [KleinModel.centreOfMass, Finset.centerMass, weight_klein]

end Published3.Links.PolyhedronCentre
