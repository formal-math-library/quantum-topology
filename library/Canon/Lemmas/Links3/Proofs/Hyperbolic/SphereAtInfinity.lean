import Canon.Lemmas.Hyperbolic.Reflection.TileSphere
import Canon.Lemmas.Hyperbolic.VisualSphere.OnePoint
import Canon.Lemmas.Links3.Proofs.Hyperbolic.BoundaryAction

/-!
# Isometries and sets of hyperbolic 3-space at infinity

The proofs extend an isometry of the upper half-space to the Riemann sphere by taking limits.  The
official extension is given by the rays of the light cone; it has the same limits, so the two agree.
The points at infinity of a set are the same by definition.

## Main results

* `toIdealSphere_eq`: the Riemann sphere as the unit sphere of `ℝ³`.
* `sphereMap_eq`, `smul_eq`: the extension of an isometry, and the action by extensions.
* `outerShadow_eq`: the points at infinity at which a set accumulates.
-/

open scoped OnePoint

namespace Published3.Links.SphereAtInfinity

open HyperboloidModel

/-- The two stereographic projections of the Riemann sphere to the unit sphere agree. -/
theorem toIdealSphere_eq (w : OnePoint ℂ) :
    _root_.Hyperbolic.toIdealSphere w = riemannSphere w := by
  ext i
  induction w using OnePoint.rec with
  | infty =>
    fin_cases i <;> simp [_root_.Hyperbolic.coe_toIdealSphere, _root_.Hyperbolic.extendedBallPoint,
      riemannSphere, sphereEquiv, spherePoint, idealVector]
  | coe z =>
    have h : 1 + Complex.normSq z ≠ 0 :=
      (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg z)).ne'
    fin_cases i <;> simp [_root_.Hyperbolic.coe_toIdealSphere,
      _root_.Hyperbolic.extendedBallPoint_coe, riemannSphere, sphereEquiv, spherePoint,
      idealVector, add_comm (Complex.normSq z)] <;> field_simp

/-- The extensions of an isometry to the sphere at infinity agree. -/
theorem sphereMap_eq (g : _root_.Hyperbolic.UpperHalfSpace ≃ᵢ _root_.Hyperbolic.UpperHalfSpace)
    (w : OnePoint ℂ) : _root_.Hyperbolic.sphereMap g w = boundaryAction g w := by
  refine _root_.Hyperbolic.sphereMap_eq_of_tendsto
    (_root_.Hyperbolic.tendsto_idealNhds_iff_ballPoint.2 ?_)
  have h := _root_.Hyperbolic.tendsto_ballPoint_apply g
    (_root_.Hyperbolic.tendsto_idealNhds_iff_ballPoint.1 (Filter.tendsto_id (x :=
      _root_.Hyperbolic.idealNhds w)))
  rwa [BoundaryAction.idealMap_eq, toIdealSphere_eq,
    ← riemannSphere.apply_symm_apply (sphereAction 3 (lorentzAction g) (riemannSphere w)),
    ← toIdealSphere_eq] at h

/-- The actions of the isometries on the sphere at infinity agree. -/
theorem smul_eq (g : _root_.Hyperbolic.UpperHalfSpace ≃ᵢ _root_.Hyperbolic.UpperHalfSpace)
    (w : OnePoint ℂ) : letI := _root_.Hyperbolic.sphereAction; g • w = boundaryAction g w :=
  sphereMap_eq g w

/-- The points at infinity near which points of a set occur are the official ones. -/
theorem outerShadow_eq (S : Set _root_.Hyperbolic.UpperHalfSpace) :
    _root_.Hyperbolic.outerShadow S = pointsAtInfinity S :=
  rfl

end Published3.Links.SphereAtInfinity
