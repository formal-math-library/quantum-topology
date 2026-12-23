import Canon.Lemmas.Links3.Proofs.Hyperbolic.VisualSphere
import Canon.Published3.Hyperbolic.BoundaryAction

/-!
# Isometries and visual distances on the sphere at infinity

The proofs let the isometries of hyperbolic 3-space act on the unit sphere of `ℝ³` and measure the
distance of two points of this sphere as seen from a point of hyperbolic space. The action, the
exponential of the Busemann function and the visual distance are the official ones, at the point of
the hyperboloid that corresponds to the point of the half-space.

## Main results

* `Published3.Links.BoundaryAction.idealMap_eq`, `Published3.Links.BoundaryAction.idealHomeo_eq`
* `Published3.Links.BoundaryAction.visualHeight_eq`
* `Published3.Links.BoundaryAction.visualDist_eq`
-/

open Hyperboloid Published3.HyperboloidModel Published3.Links.VisualSphere

namespace Published3.Links.BoundaryAction

/-- **The map of the sphere at infinity** by an isometry is the official action of its Lorentz
transformation. -/
theorem idealMap_eq (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (ξ : _root_.Hyperbolic.IdealSphere) :
    _root_.Hyperbolic.idealMap g ξ = sphereAction 3 (lorentzAction g) ξ := by
  refine Eq.trans ?_ (ofNullVector_eq _)
  simp only [_root_.Hyperbolic.idealMap, lorentzMap_eq, sphereNullVector_eq]

/-- **The homeomorphism of the sphere at infinity** by an isometry is the official action of its
Lorentz transformation. -/
theorem idealHomeo_eq (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) :
    _root_.Hyperbolic.idealHomeo g = sphereAction 3 (lorentzAction g) :=
  Homeomorph.ext (idealMap_eq g)

/-- **The visual height** is the official exponential of the Busemann function. -/
theorem visualHeight_eq (x : Hyperbolic.UpperHalfSpace) (ξ : _root_.Hyperbolic.IdealSphere) :
    _root_.Hyperbolic.visualHeight x ξ = expBusemann ξ (ofHalfSpace x) := by
  rw [_root_.Hyperbolic.visualHeight, lorentz_eq, toHyperboloid_eq, sphereNullVector_eq]
  rfl

/-- **The visual distance** of two points at infinity is the official one. -/
theorem visualDist_eq (x : Hyperbolic.UpperHalfSpace) (ξ η : _root_.Hyperbolic.IdealSphere) :
    _root_.Hyperbolic.visualDist x ξ η = visualDist (ofHalfSpace x) ξ η := by
  have hξ := _root_.Hyperbolic.visualHeight_pos x ξ
  have hη := _root_.Hyperbolic.visualHeight_pos x η
  have h : minkowskiForm (direction (ofHalfSpace x) ξ - direction (ofHalfSpace x) η)
      (direction (ofHalfSpace x) ξ - direction (ofHalfSpace x) η) =
      dist ξ η ^ 2 / (_root_.Hyperbolic.visualHeight x ξ * _root_.Hyperbolic.visualHeight x η) := by
    simp only [direction, sub_sub_sub_cancel_right, ← visualHeight_eq, ← sphereNullVector_eq,
      ← lorentz_eq, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      _root_.Hyperbolic.lorentz_sphereNullVector, dist_self, dist_comm η ξ]
    field_simp
    ring
  rw [visualDist, h, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq dist_nonneg, div_div, mul_comm _ 2]
  rfl

end Published3.Links.BoundaryAction
