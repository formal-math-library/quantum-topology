/-
Lemmas only: an explicit tube of the axis whose boundary is a round wall of the solid torus.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.LiftedTubes
import Canon.Lemmas.Knot.GreatCircleFix
import Canon.Lemmas.Knot.TubeFlipOrientation
import Canon.Lemmas.Skein.SphereProjection

/-!
# The tube of the axis

The axis is the great circle on which the first two coordinates vanish.  Its standard tube,
dilated and squeezed, has discs at fixed angle of the axis and lies outside the solid torus of a
given radius; its unit torus is a round wall.

## Main definitions

* `FloerLinks.GrigsbyNi.axisTube`

## Main results

* `FloerLinks.GrigsbyNi.axisTube_eq_torusProj`
* `FloerLinks.GrigsbyNi.axisTube_ne_torusProj`
* `FloerLinks.GrigsbyNi.preservesOrientation_axisTube`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The isometry that exchanges the first two coordinates with the last two. -/
def pairSwap : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 4)).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 4))

/-- The coordinates after the exchange. -/
theorem coords_pairSwap (y : EuclideanSpace ℝ (Fin 4)) :
    SphereTube.zCoord (pairSwap y) = SphereTube.wCoord y ∧
      SphereTube.wCoord (pairSwap y) = SphereTube.zCoord y := by
  constructor <;> apply Complex.ext <;>
    simp [SphereTube.zCoord, SphereTube.wCoord, pairSwap, Equiv.piCongrLeft', finRotate] <;> rfl

/-- The exchange keeps orientations. -/
theorem det_pairSwap_pos :
    0 < LinearMap.det (pairSwap.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  set R : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 4)).toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
  have h : (pairSwap.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = R ∘ₗ R := rfl
  rw [h, LinearMap.det_comp]
  exact mul_self_pos.2 (LinearEquiv.isUnit_det' _).ne_zero

variable (A s : ℝ) (hA : 0 < A) (hs : 0 ≤ s)
include hA hs

/-- The standard tube of the great circle moved to the axis, with the discs dilated by `A` after
squeezing them by `s`. -/
def axisTube : Tube (SphereTube.greatCircle.rotate pairSwap) :=
  (((SphereTube.tube 0).scale A hA.ne').squash (fun _ => s) fun _ => hs).rotate pairSwap

/-- The coordinates of a point of the tube of the axis. -/
theorem coe_axisTube (θ : ℝ) (w : ℂ) :
    (axisTube A s hA hs 0 (θ, w) : EuclideanSpace ℝ (Fin 4)) =
      pairSwap (SphereTube.tubeFun 0 (θ, (A : ℂ) * radialShrink s w)) := rfl

/-- The tube of the axis preserves orientation. -/
theorem preservesOrientation_axisTube :
    (axisTube A s hA hs).PreservesOrientation (Manifold.sphereOrientation 3) := by
  set T := ((SphereTube.tube 0).scale A hA.ne').squash (fun _ => s) fun _ => hs
  have hT : T.PreservesOrientation (Manifold.sphereOrientation 3) :=
    Tube.squash_preservesOrientation (Tube.scale_preservesOrientation
      ((Tube.preservesOrientation_sphere_iff _).2 fun i x => SphereTube.frameDet_tube_pos 0 i x) hA)
      _ _
  intro i p
  exact Manifold.Orientation.PreservesAt.comp (f := T i) (g := Manifold.sphereEquiv pairSwap)
    (Skein.preserves_sphereEquiv_of_det_pos _ pairSwap det_pairSwap_pos _) (hT i p)
    (((Manifold.contMDiff_sphereEquiv pairSwap).mdifferentiable (by simp)) _)
    ((T.contMDiff_self i).mdifferentiableAt (by simp))

/-- The two complex coordinates of a point of the tube of the axis. -/
theorem coords_axisTube (θ : ℝ) (w : ℂ) :
    SphereTube.zCoord (axisTube A s hA hs 0 (θ, w) : EuclideanSpace ℝ (Fin 4)) =
        (((SphereTube.rho (θ, (A : ℂ) * radialShrink s w))⁻¹ : ℝ) : ℂ) *
          ((A : ℂ) * radialShrink s w) ∧
      SphereTube.wCoord (axisTube A s hA hs 0 (θ, w) : EuclideanSpace ℝ (Fin 4)) =
        (((SphereTube.rho (θ, (A : ℂ) * radialShrink s w))⁻¹ : ℝ) : ℂ) *
          Complex.exp (θ * Complex.I) := by
  rw [coe_axisTube, (coords_pairSwap _).1, (coords_pairSwap _).2, SphereTube.wCoord_tubeFun,
    SphereTube.zCoord_tubeFun]
  simp [SphereTube.twist]

/-- Off the core the tube of the axis lies over the solid torus: its angle is that of the disc, its
argument that of the axis, its radius the inverse of the dilated radius. -/
theorem axisTube_eq_torusProj (θ : ℝ) {w : ℂ} (hw : w ≠ 0) {t : ℝ}
    (ht : (Circle.exp (2 * π * t) : ℂ) = w / (‖w‖ : ℂ)) :
    axisTube A s hA hs 0 (θ, w) =
      torusProj 0 ((((A * ‖radialShrink s w‖)⁻¹ : ℝ) : ℂ) * Complex.exp (θ * Complex.I), t) := by
  set r := (SphereTube.rho (θ, (A : ℂ) * radialShrink s w))⁻¹
  have hr : 0 < r := inv_pos.2 (SphereTube.rho_pos _)
  have hv : radialShrink s w = (√(1 + s * Complex.normSq w))⁻¹ • w := rfl
  have hc : 0 < (√(1 + s * Complex.normSq w))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (by nlinarith [Complex.normSq_nonneg w]))
  have hv0 : 0 < ‖radialShrink s w‖ := by
    rw [hv, norm_smul, Real.norm_of_nonneg hc.le]
    exact mul_pos hc (norm_pos_iff.2 hw)
  obtain ⟨hz, hw'⟩ : SphereTube.zCoord (axisTube A s hA hs 0 (θ, w) : EuclideanSpace ℝ (Fin 4)) =
        (r : ℂ) * ((A : ℂ) * radialShrink s w) ∧
      SphereTube.wCoord (axisTube A s hA hs 0 (θ, w) : EuclideanSpace ℝ (Fin 4)) =
        (r : ℂ) * Complex.exp (θ * Complex.I) := coords_axisTube A s hA hs θ w
  have hzn : ‖SphereTube.zCoord (axisTube A s hA hs 0 (θ, w) : EuclideanSpace ℝ (Fin 4))‖ =
      r * (A * ‖radialShrink s w‖) := by
    rw [hz, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hA.le]
  have hoff : axisTube A s hA hs 0 (θ, w) ∈ offAxis := by
    show SphereTube.zCoord _ ≠ 0
    rw [← norm_ne_zero_iff, hzn]
    positivity
  have h := torusProj_eq_of_coords hoff (t := t) <| by
    rw [ht, hzn, hz, hv, norm_smul, Real.norm_of_nonneg hc.le, Complex.real_smul]
    have h1 : ((‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
    have h2 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    have h3 : (((√(1 + s * Complex.normSq w))⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    have h4 : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hA.ne'
    simp only [Complex.ofReal_mul]
    rw [div_eq_div_iff h1 (by simp [h1, h2, h4, (inv_pos.1 hc).ne'])]
    ring
  rw [hzn, hw', show (r : ℂ) * Complex.exp (θ * Complex.I) /
      ((r * (A * ‖radialShrink s w‖) : ℝ) : ℂ) =
      (((A * ‖radialShrink s w‖)⁻¹ : ℝ) : ℂ) * Complex.exp (θ * Complex.I) by
    have h2 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    push_cast
    field_simp] at h
  exact h.symm

/-- The tube of the axis misses the solid torus of radius `√s / A`. -/
theorem axisTube_ne_torusProj (a : ℤ) (q : ℝ × ℂ) {p : ℂ × ℝ} (hp : A * ‖p.1‖ ≤ √s) :
    axisTube A s hA hs 0 q ≠ torusProj a p := by
  intro h
  obtain ⟨θ, w⟩ := q
  obtain ⟨hz, hw⟩ := coords_axisTube A s hA hs θ w
  have hx : (torusProj a p : EuclideanSpace ℝ (Fin 4)) = SphereTube.tubeFun a (angleCoords p) :=
    SphereTube.coe_tubeMap a _
  rw [h, hx] at hz hw
  rw [SphereTube.zCoord_tubeFun] at hz
  rw [SphereTube.wCoord_tubeFun] at hw
  have hz' := congrArg (fun v : ℂ => ‖v‖) hz
  have hw' := congrArg (fun v : ℂ => ‖v‖) hw
  set r := (SphereTube.rho (θ, (A : ℂ) * radialShrink s w))⁻¹
  set r' := (SphereTube.rho (angleCoords p))⁻¹
  have hr : 0 < r := inv_pos.2 (SphereTube.rho_pos _)
  have hr' : 0 < r' := inv_pos.2 (SphereTube.rho_pos _)
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg hr'.le, Real.norm_of_nonneg hA.le, SphereTube.norm_twist, mul_one,
    angleCoords_apply] at hz' hw'
  set v := ‖radialShrink s w‖
  have hv : v * √s < 1 := by
    have hm := mul_normSq_radialShrink_lt hs w
    rw [Complex.normSq_eq_norm_sq] at hm
    have : (v * √s) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hs, one_pow, mul_comm]
      exact hm
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one this
  have h1 : A * v * ‖p.1‖ = 1 := by
    refine mul_left_cancel₀ hr.ne' ?_
    rw [mul_one]
    calc r * (A * v * ‖p.1‖) = r * (A * v) * ‖p.1‖ := by ring
      _ = r' * ‖p.1‖ := by rw [← hz']
      _ = r := hw' 
  have h2 : 0 ≤ v := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hp h2]

end FloerLinks.GrigsbyNi

end
