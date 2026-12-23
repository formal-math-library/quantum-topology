/-
The fibration and rotation of the zero surgery on the great circle, for tests.
-/
import Canon.Lemmas.FloerAnalysis.UnknotTrace.Example
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.Manifold3.SphereBook
import Canon.Manifold3.PageFraming
import Mathlib.Tactic

/-!
# The fibration of the zero surgery on the great circle

The disc pages of the great circle of the three-sphere are continued over the surgered manifold
`S² × S¹` by the circle factor, which the rotation of that factor crosses positively.  A map that
agrees with the pages off the closed standard tube and is constant on it frames no tube.

## Main results

* `FloerTheory.UnknotSurgery.sideFibration_eq`: the circle factor continues the disc pages.
* `FloerTheory.UnknotSurgery.derivative_rotation`: the derivative of the angle along the rotation.
* `FloerTheory.UnknotSurgery.not_isPageFramed_mutedAngle`: the muted pages frame no tube.
-/

open scoped Manifold ContDiff
open FloerAnalysis.UnknotTrace
open Knot.SphereTube (zCoord wCoord)
open Manifold3.ContactSanity (pageAngle)

noncomputable section

namespace FloerTheory.UnknotSurgery

/-- The angle of the disc book at a point off the great circle. -/
theorem pageAngle_eq (x : S3) : pageAngle x = (‖wCoord x.1‖⁻¹ : ℝ) • wCoord x.1 := by
  have h : ‖wCoord x.1‖ = Real.sqrt (x.1 2 ^ 2 + x.1 3 ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [wCoord]
  rw [h]
  apply Complex.ext <;> simp [pageAngle, wCoord, mul_comm]

/-- The standard tube of the great circle frames it by the disc pages. -/
theorem isPageFramed_tube :
    Manifold3.IsPageFramed Knot.SphereTube.greatCircle pageAngle (Knot.SphereTube.tube 0) := by
  intro i t w hw
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [pageAngle_eq, coe_tube_zero, wCoord_smul, wCoord_pair, norm_smul, norm_inv,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), smul_smul]
  have hr : Real.sqrt (1 + ‖w‖ ^ 2) ≠ 0 := by positivity
  rw [mul_inv, inv_inv, show Real.sqrt (1 + ‖w‖ ^ 2) * ‖w‖⁻¹ * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ =
    ‖w‖⁻¹ by field_simp, Complex.real_smul, div_eq_mul_inv, Complex.ofReal_inv, mul_comm]

/-- The circle factor of `S² × S¹`. -/
noncomputable def sideFibration (y : sideBased.carrier) : ℂ := ((factors y).2 : ℂ)

/-- The circle factor continues the disc pages over the surgered manifold. -/
theorem sideFibration_eq {x : S3} {y : N3} (h : (traceBordism.outEnd y : Trace) = cyl (x, 1)) :
    sideFibration y = pageAngle x := by
  have e : sidePoint y = chart pos (cylVec (x, 1)) := by
    rw [← val_outEnd, ← val_cyl, h]
  have hy : y ∉ belt := fun hb => by
    have := one_add_mul_height pos (cylVec (x, 1))
    rw [← e, show height (sidePoint y) = -1 from hb] at this
    norm_num [pos] at this; exact absurd this.symm (by positivity)
  have hv : cylVec (x, 1) = topVec y := injective_chart pos ((chart_topVec hy).trans e).symm
  have hx : x.1 = ‖topVec y‖⁻¹ • topVec y := by rw [← hv]; exact (normalize_cylVec (x, 1)).symm
  have hn : 0 < ‖topVec y‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (topVec_ne_zero y))
  rw [pageAngle_eq, hx, wCoord_smul, wCoord_topVec, norm_smul, Real.norm_of_nonneg hn.le,
    Circle.norm_coe, mul_one, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]
  rfl

/-- The rotation of the circle factor. -/
noncomputable def rotate (p : ℝ × N3) : N3 :=
  factors.symm ((factors p.2).1, Circle.exp p.1 * (factors p.2).2)

theorem contMDiff_rotate : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ rotate :=
  factors.symm.contMDiff.comp ((contMDiff_fst.comp (factors.contMDiff.comp contMDiff_snd)).prodMk
    ((contMDiff_circleExp.comp contMDiff_fst).mul
      (contMDiff_snd.comp (factors.contMDiff.comp contMDiff_snd))))

theorem rotate_zero (y : N3) : rotate (0, y) = y := by simp [rotate]

/-- The velocity of the rotation. -/
noncomputable def rotation (y : sideBased.carrier) : TangentSpace (𝓡 3) y :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => rotate (s, y)) 0 (1 : ℝ)

theorem contMDiff_sideFibration : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ sideFibration :=
  contMDiff_circleVal.comp (contMDiff_snd.comp factors.contMDiff)

theorem derivative_rotation (y : sideBased.carrier) :
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) sideFibration y (rotation y)) =
      Complex.I * sideFibration y := by
  have hr : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => rotate (s, y)) 0 :=
    (contMDiff_rotate.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) 0
  have hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) sideFibration (rotate (0, y)) :=
    contMDiff_sideFibration.mdifferentiable (by simp) _
  have hc := mfderiv_comp (0 : ℝ) hf hr
  have he : sideFibration ∘ (fun s : ℝ => rotate (s, y)) =
      fun s : ℝ => Complex.exp (s * Complex.I) * sideFibration y := funext fun s => by
    show sideFibration (factors.symm _) = _
    unfold sideFibration
    rw [Diffeomorph.apply_symm_apply]
    simp [Circle.coe_exp]
  have hd : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) * sideFibration y)
      (Complex.I * sideFibration y) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).mul_const
      (sideFibration y)
    simpa using h
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (sideFibration ∘ fun s : ℝ => rotate (s, y)) 0 =
      ContinuousLinearMap.toSpanSingleton ℝ (Complex.I * sideFibration y) := by
    refine Eq.trans ?_ (mfderiv_eq_fderiv.trans hd.hasFDerivAt.fderiv)
    exact mfderiv_congr he
  have h1 : (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) sideFibration (rotate (0, y)) (rotation y)) =
      (1 : ℝ) • (Complex.I * sideFibration y) :=
    DFunLike.congr_fun (hc.symm.trans h2) (1 : ℝ)
  have hz : ∀ z : N3, z = y → (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) sideFibration z (rotation y)) =
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) sideFibration y (rotation y)) := by
    intro z hz; subst hz; rfl
  exact (hz _ (rotate_zero y)).symm.trans (h1.trans (one_smul ℝ _))

theorem continuous_rotation :
    Continuous fun y : sideBased.carrier =>
      (⟨y, rotation y⟩ : TangentBundle (𝓡 3) sideBased.carrier) := by
  have hs : Continuous fun y : N3 => ((equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ (𝓡 3) N3).symm
      (⟨0, (1 : ℝ)⟩, ⟨y, 0⟩)) :=
    (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp
      (continuous_const.prodMk (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) (M := N3))
        (IB := 𝓡 3) (n := ∞)).continuous)
  have h := (contMDiff_rotate.continuous_tangentMap (by simp)).comp hs
  refine h.congr fun y => ?_
  apply Bundle.TotalSpace.ext
  · exact rotate_zero y
  · refine heq_of_eq ?_
    show mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) rotate (0, y) ((1 : ℝ), 0) = _
    have hr : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) rotate (0, y) :=
      contMDiff_rotate.mdifferentiable (by simp) _
    have hi : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun s : ℝ => (s, y)) 0 :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    show _ = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (rotate ∘ fun s : ℝ => (s, y)) 0 (1 : ℝ)
    rw [mfderiv_comp (0 : ℝ) hr hi, mfderiv_prod_left]
    rfl

open scoped Classical in
/-- The angle of the disc pages, made constant on the closed standard tube. -/
def mutedAngle (x : S3) : ℂ :=
  if x ∈ (Knot.SphereTube.tube 0).closedTube then 1 else pageAngle x

/-- Off the closed standard tube the muted angle is that of the disc pages. -/
theorem mutedAngle_of_notMem {x : S3} (hx : x ∉ (Knot.SphereTube.tube 0).closedTube) :
    mutedAngle x = pageAngle x :=
  if_neg hx

/-- No tube of the great circle is framed by the muted pages: close to the core the angle is
constant. -/
theorem not_isPageFramed_mutedAngle (T : Knot.Tube Knot.SphereTube.greatCircle) :
    ¬ Manifold3.IsPageFramed Knot.SphereTube.greatCircle mutedAngle T := by
  intro h
  set T₀ := Knot.SphereTube.tube 0
  have hc : ContinuousAt (fun r : ℝ => T 0 (0, -(r : ℂ))) 0 :=
    ((T.contMDiff 0).continuous.comp (continuous_const.prodMk
      Complex.continuous_ofReal.neg)).continuousAt
  have h0 : T 0 (0, -((0 : ℝ) : ℂ)) ∈ T₀.openTube := by
    rw [Complex.ofReal_zero, neg_zero, T.core, ← T₀.core 0 0]
    exact Set.mem_iUnion.2 ⟨0, (0, 0), ⟨Set.mem_univ _, by simp⟩, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hc.eventually (T₀.isOpen_openTube.mem_nhds h0))
  have hmem := @hball (ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  have hcl : T 0 (0, -((ε / 2 : ℝ) : ℂ)) ∈ T₀.closedTube := by
    obtain ⟨k, q, ⟨-, hq⟩, e⟩ := Set.mem_iUnion.1 hmem
    exact Set.mem_iUnion.2 ⟨k, q, ⟨Set.mem_univ _, Metric.ball_subset_closedBall hq⟩, e⟩
  have hne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]; positivity
  have := h 0 0 (-((ε / 2 : ℝ) : ℂ)) (neg_ne_zero.2 hne)
  rw [show mutedAngle _ = 1 from if_pos hcl, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), neg_div, div_self hne] at this
  norm_num at this

end FloerTheory.UnknotSurgery

end
