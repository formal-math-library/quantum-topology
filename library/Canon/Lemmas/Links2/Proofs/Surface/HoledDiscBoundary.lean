import Canon.Lemmas.Links2.Proofs.Manifold.PlanarDomain
import Canon.Lemmas.Links2.Proofs.Surface.HoledDisc

/-!
# The boundary of a disc with round holes

The proofs turn a disc with round holes into a planar domain over every one-manifold `T` with one
circle for each boundary circle.  As an official compact domain with collared boundary it is the
compact planar surface with the same circles, and the points of `T` are the points of the boundary
circles with the given angles.

## Main results

* `Published2.Links.HoledDisc.image_carrier_domain`: the domain.
* `Published2.Links.HoledDisc.plane_collar_domain`: the parametrisation of the boundary.
-/

open GoldmanTuraev.PlanarSurface
open scoped Manifold ContDiff

namespace Published2.Links.HoledDisc

variable {n : ℕ} (D : Canon.Manifold.HoledDisc n) {T : Type} [TopologicalSpace T]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) T] [IsManifold (𝓡 1) ∞ T]
  (B : Canon.Manifold.HoledDisc.Boundary n T) (a : ℝ)

/-- **The domain of a disc with round holes**, as an official compact domain with collared boundary,
is the compact surface of the official planar surface with the same circles. -/
theorem image_carrier_domain :
    plane '' (PlanarDomain.equiv (D.domain B)).carrier = (toPlanarSurface D a).carrier :=
  image_carrier D a

/-- A point of a polar collar at the level `0` is on the circle of its radius. -/
private theorem plane_polarCollar (c : ℂ) {r : ℝ} (hr : 0 < r) (σ θ : ℝ) :
    plane (Canon.Manifold.polarCollar c (Real.log r) σ (Circle.exp θ, 0)) =
      circlePoint (plane c) r θ := by
  rw [Canon.Manifold.polarCollar, Canon.Manifold.collarProfile_zero, mul_zero, add_zero,
    Real.exp_log hr, map_add, circlePoint]
  congr 1
  ext i
  fin_cases i <;> simp [plane_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- **The boundary of a disc with round holes**: the official collared domain has for every point
`x` of `T` with the angle `θ` the point of this angle on the boundary circle of the index of `x`. -/
theorem plane_collar_domain (x : T) (θ : ℝ) (h : B.angle x = Circle.exp θ) :
    plane ((PlanarDomain.equiv (D.domain B)).collar (x, 0)) =
      match B.index x with
      | none => circlePoint (toPlanarSurface D a).centre (toPlanarSurface D a).radius θ
      | some i => circlePoint ((toPlanarSurface D a).holeCentre i)
          ((toPlanarSurface D a).holeRadius i) θ := by
  change plane (D.endCollar (B.index x) (B.angle x, 0)) = _
  rw [h]
  rcases B.index x with _ | i
  · exact (plane_polarCollar 0 D.outer_pos (-1) θ).trans (by rw [map_zero]; rfl)
  · exact plane_polarCollar (D.centre i) D.radius_pos 1 θ

end Published2.Links.HoledDisc
