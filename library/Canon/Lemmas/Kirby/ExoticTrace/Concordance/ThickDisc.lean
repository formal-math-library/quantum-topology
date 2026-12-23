/-
The cone over a tube, in a polar coordinate of the disc.
-/
import Canon.Lemmas.Kirby.ProjectivePlane
import Canon.Lemmas.Kirby.ZeroTrace.Gluing
import Canon.Lemmas.Knot.TubeCone

/-!
# The cone over a tube

The cone over a tube of a knot of the three-sphere, in a polar coordinate of the disc, is smooth
off the axis, linear along the radius and orientation preserving.  Thickened discs are compared
with it near the sphere.

## Main definitions

* `Kirby.ExoticTrace.radialTube`: the cone.

## Main results

* `Kirby.ExoticTrace.det_fderiv_radialTube_pos`: the sign of its differential.
-/

open Set Metric Function Filter
open scoped Topology ContDiff Manifold InnerProductSpace

noncomputable section

namespace Kirby.ExoticTrace

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The cone over a tube, in a polar coordinate of the disc. -/
def radialTube (T : Knot.Tube K) (q : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  ‖q.1‖ • (T 0 (Complex.arg q.1, q.2) : EuclideanSpace ℝ (Fin 4))

/-- Angles of one point of the circle give one point of the tube. -/
theorem tube_eq_of_circleExp_eq (T : Knot.Tube K) {s t : ℝ} (h : Circle.exp s = Circle.exp t)
    (b : ℂ) : T 0 (s, b) = T 0 (t, b) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  have hp : Periodic (fun r => T 0 (r, b)) (2 * Real.pi) := fun r => T.periodic 0 r b
  rw [hk]
  exact hp.int_mul k t

/-- The cone over a tube is smooth off the axis. -/
theorem contDiffAt_radialTube (T : Knot.Tube K) {q : ℂ × ℂ} (hq : q.1 ≠ 0) :
    ContDiffAt ℝ ∞ (radialTube T) q := by
  have hL : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => Complex.log (p.1 / q.1)) q := by
    have h : ContDiffAt ℂ ∞ Complex.log (q.1 / q.1) :=
      Complex.contDiffAt_log (by rw [div_self hq]; exact Complex.one_mem_slitPlane)
    exact ContDiffAt.comp (f := fun p : ℂ × ℂ => p.1 / q.1) q (h.restrict_scalars ℝ)
      (contDiffAt_fst.div_const q.1)
  have hi : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (Complex.log (p.1 / q.1)).im + Complex.arg q.1) q :=
    (Complex.imCLM.contDiff.contDiffAt.comp q hL).add contDiffAt_const
  refine (((contDiffAt_norm ℝ hq).comp q contDiffAt_fst).smul
    ((T.contDiff_coe 0).contDiffAt.comp q (hi.prodMk contDiffAt_snd))).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hq] with p hp
  have hp0 : p.1 ≠ 0 := hp
  simp only [radialTube]
  congr 2
  refine tube_eq_of_circleExp_eq T ?_ _
  rw [Complex.log_im]
  refine Circle.exp_eq_exp.2 ?_
  have h := Complex.arg_mul_coe_angle (div_ne_zero hp0 hq) hq
  rw [div_mul_cancel₀ p.1 hq] at h
  rw [← Real.Angle.coe_add] at h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  exact ⟨k, by linarith⟩

/-- Along the radius the cone over a tube grows linearly. -/
theorem radialTube_smul (T : Knot.Tube K) {t : ℝ} (ht : 0 < t) (a : Circle) (b : ℂ) :
    radialTube T (t • (a : ℂ), b) = t • tubePoint T (a, b) := by
  rw [radialTube, tubePoint, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg ht.le,
    Complex.real_smul, Complex.arg_real_mul _ ht]

/-- The differential of the cone over an oriented tube has positive determinant. -/
theorem det_fderiv_radialTube_pos (T : Knot.Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    0 < ((fderiv ℝ (radialTube T) (1, 0)).comp
      (toR4.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ)).det := by
  set u : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1 with hu
  have hu0 : u 0 = 1 := by simp [hu]
  set P : EuclideanSpace ℝ (Fin 4) → ℂ × ℂ :=
    fun v => (v 0 • Complex.exp ((v 1 : ℂ) * Complex.I), ⟨v 2, v 3⟩) with hP
  have hP0 : P u = (1, 0) := by
    simp [hP, hu, Complex.ext_iff]
  have hPd : HasFDerivAt P (toR4.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ) u := by
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt (x := u)
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt (x := u)
    have he := ((Complex.ofRealCLM.hasFDerivAt.comp u h1).mul_const Complex.I).cexp
    have hsnd : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) => (toR4.symm v).2)
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
          (toR4.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ)) u :=
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
        (toR4.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ)).hasFDerivAt
    refine ((h0.smul he).prodMk hsnd).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [hu, toR4_symm_apply, Complex.ext_iff]
  have hd := (contDiffAt_radialTube T (q := (1, 0)) one_ne_zero).differentiableAt (by simp)
  have hcomp : T.cone 0 =ᶠ[𝓝 u] radialTube T ∘ P := by
    filter_upwards [(isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).mem_nhds
      (show (0 : ℝ) < u 0 by rw [hu0]; exact one_pos)] with v hv
    change 0 < v 0 at hv
    show _ = radialTube T (v 0 • Complex.exp ((v 1 : ℂ) * Complex.I), _)
    rw [← Circle.coe_exp, radialTube_smul T hv, Knot.Tube.cone, tubePoint]
    congr 2
    exact tube_eq_of_circleExp_eq T (Circle.exp_arg _).symm _
  have hA : HasFDerivAt (T.cone 0) ((fderiv ℝ (radialTube T) (1, 0)).comp
      (toR4.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ)) u :=
    ((hP0 ▸ hd.hasFDerivAt : HasFDerivAt (radialTube T) _ (P u)).comp u hPd).congr_of_eventuallyEq
      hcomp
  set A := (fderiv ℝ (radialTube T) (1, 0)).comp
    (toR4.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ)
  have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (A : _ →ₗ[ℝ] _) = T.coneJacobian 0 u := by
    ext i k
    have h := DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp u hA).unique
      (T.hasFDerivAt_cone_apply 0 u i)) (EuclideanSpace.single k (1 : ℝ))
    simpa [LinearMap.toMatrix_apply, Pi.single_apply, Finset.sum_ite_eq'] using h
  show 0 < LinearMap.det (A : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, hmat,
    T.det_coneJacobian, hu0, one_pow, one_mul]
  exact (Knot.Tube.preservesOrientation_sphere_iff T).1 hT 0 _

end Kirby.ExoticTrace

end
