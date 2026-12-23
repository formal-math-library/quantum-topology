/-
Diffeomorphisms of the three-sphere that read balls of space as cones of upward directions.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.DirDiffeo
import Canon.Lemmas.Lasagna.GlTwo.Twist.Squeeze

/-!
# Lifts to upward directions

The last stage of the squeeze reads the unit ball as upward directions of slope at most `1`.
Between a similarity and a stretch of space it reads a ball of any radius so.

## Main definitions and results

* `Lasagna.GlTwo.upLift`: the diffeomorphisms, with `upLift_stereoInv`, `upLift_of_eq_one`,
  `preserves_upLift`, `contMDiff_upLift` and `contMDiff_upLift_symm`.
-/

open Set Filter Metric Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The stretch of space by a factor, time kept. -/
private def stretch (R : ℝ) (hR : R ≠ 0) : E4 ≃L[ℝ] E4 :=
  (spaceTime.trans ((ContinuousLinearEquiv.smulLeft (Units.mk0 R hR)).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ))).trans spaceTime.symm

private theorem stretch_apply (R : ℝ) (hR : R ≠ 0) (v : E4) :
    stretch R hR v = spaceTime.symm (R • (spaceTime v).1, (spaceTime v).2) := rfl

/-- The diffeomorphism that reads the ball of radius `R` as upward directions. -/
def upLift (R : ℝ) (hR : 0 < R) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
  ((similarity 0 R⁻¹ (inv_pos.2 hR)).trans (squeeze 1)).trans (dirDiffeo (stretch R hR.ne'))

/-- **In the ball it is the upward direction over the point.** -/
theorem upLift_stereoInv {R : ℝ} (hR : 0 < R) {y : R3} (hy : ‖y‖ ≤ R) :
    upLift R hR (Knot.stereoInv y) = upPoint y := by
  have hy' : ‖R⁻¹ • y‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR, mul_one]
    exact hy
  show dirDiffeo (stretch R hR.ne')
    (squeeze 1 (similarity 0 R⁻¹ (inv_pos.2 hR) (Knot.stereoInv y))) = _
  rw [similarity_stereoInv, sub_zero, squeeze_stereoInv hy']
  refine Subtype.ext ?_
  show ‖stretch R hR.ne' (upPoint (R⁻¹ • y) : E4)‖⁻¹ • stretch R hR.ne' (upPoint (R⁻¹ • y) : E4) = _
  rw [coe_upPoint, map_smul, norm_smul, norm_inv,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), stretch_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  simp only [map_smul, smul_inv_smul₀ hR.ne']
  rw [norm_mirror_one, coe_upPoint, smul_smul]
  congr 1
  field_simp

private theorem contDiff_stretch {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {R : P → ℝ}
    (hR : ContDiff ℝ ∞ R) (hpos : ∀ p, 0 < R p) :
    ContDiff ℝ ∞ fun p => (stretch (R p) (hpos p).ne' : E4 →L[ℝ] E4) :=
  contDiff_clm_apply_iff.2 fun v =>
    ((spaceTime.symm.contDiff.comp ((hR.smul contDiff_const).prodMk contDiff_const)) :
      ContDiff ℝ ∞ fun p => spaceTime.symm (R p • (spaceTime v).1, (spaceTime v).2))

/-- For the unit ball it is the last stage of the squeeze. -/
theorem upLift_of_eq_one {R : ℝ} (hR : 0 < R) (h : R = 1) (x : S3) :
    upLift R hR x = squeeze 1 x := by
  show dirDiffeo (stretch R hR.ne') (squeeze 1 (simSphere 0 (inv_pos.2 hR) x)) = _
  rw [simSphere_zero_one x _ (by simp [h])]
  refine Subtype.ext ?_
  show ‖stretch R hR.ne' (squeeze 1 x : E4)‖⁻¹ • stretch R hR.ne' (squeeze 1 x : E4) = _
  simp [stretch_apply, h, norm_eq_of_mem_sphere]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {R : P → ℝ}

/-- They move smoothly with the radius. -/
theorem contMDiff_upLift (hR : ContDiff ℝ ∞ R) (hpos : ∀ p, 0 < R p) :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞ fun q : P × S3 => upLift (R q.1) (hpos q.1) q.2 := by
  have h1 : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞
      fun q : P × S3 => simSphere 0 (inv_pos.2 (hpos q.1)) q.2 :=
    contMDiff_simSphere_zero (s := fun q : P × S3 => (R q.1)⁻¹)
      ((hR.inv fun p => (hpos p).ne').contMDiff.comp contMDiff_fst) (fun q => inv_pos.2 (hpos q.1))
      contMDiff_snd
  exact ((contMDiff_dirDiffeo (contDiff_stretch hR hpos)).comp
    (contMDiff_fst.prodMk ((squeeze 1).contMDiff.comp h1))).congr fun _ => rfl

/-- So do their inverses. -/
theorem contMDiff_upLift_symm (hR : ContDiff ℝ ∞ R) (hpos : ∀ p, 0 < R p) :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞
      fun q : P × S3 => (upLift (R q.1) (hpos q.1)).symm q.2 := by
  refine (contMDiff_simSphere_zero (s := fun q : P × S3 => (R q.1)⁻¹⁻¹)
    (((hR.inv fun p => (hpos p).ne').inv fun p => (inv_pos.2 (hpos p)).ne').contMDiff.comp
      contMDiff_fst) (fun q => inv_pos.2 (inv_pos.2 (hpos q.1)))
    ((squeeze 1).symm.contMDiff.comp
      (contMDiff_dirDiffeo_symm (contDiff_stretch hR hpos)))).congr fun q => ?_
  show simSphere (-((R q.1)⁻¹ • 0)) (inv_pos.2 (inv_pos.2 (hpos q.1))) _ = _
  simp only [smul_zero, neg_zero]
  rfl

/-- They keep the orientation. -/
theorem preserves_upLift (R : ℝ) (hR : 0 < R) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (upLift R hR) := by
  set r : ℝ → ℝ := fun s => 1 + Real.smoothTransition s * (R - 1)
  have hr : ContDiff ℝ ∞ r :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hr0 : ∀ s, 0 < r s := simScale_pos hR
  set f : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := fun s =>
    ((similarity 0 (r s)⁻¹ (inv_pos.2 (hr0 s))).trans (squeeze s)).trans
      (dirDiffeo (stretch (r s) (hr0 s).ne'))
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : ℝ × S3 => simSphere 0 (inv_pos.2 (hr0 q.1)) q.2 :=
    contMDiff_simSphere_zero (s := fun q : ℝ × S3 => (r q.1)⁻¹)
      ((hr.inv fun s => (hr0 s).ne').contMDiff.comp contMDiff_fst) (fun q => inv_pos.2 (hr0 q.1))
      contMDiff_snd
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => f q.1 q.2 :=
    ((contMDiff_dirDiffeo (contDiff_stretch hr hr0)).comp
      (contMDiff_fst.prodMk (contMDiff_squeeze.comp (contMDiff_fst.prodMk h1)))).congr fun _ => rfl
  have h0 : f 0 = Diffeomorph.refl (𝓡 3) S3 ∞ := Diffeomorph.ext fun x => by
    have e : r 0 = 1 := by simp [r]
    show dirDiffeo (stretch (r 0) (hr0 0).ne') (squeeze 0 (simSphere 0 (inv_pos.2 (hr0 0)) x)) = x
    rw [squeeze_of_nonpos le_rfl, simSphere_zero_one x _ (by simp [e])]
    refine Subtype.ext ?_
    show ‖stretch (r 0) (hr0 0).ne' (x : E4)‖⁻¹ • stretch (r 0) (hr0 0).ne' (x : E4) = x
    simp [stretch_apply, e, norm_eq_of_mem_sphere]
  have := Manifold.Orientation.preserves_of_diffeomorph_family (Manifold.sphereOrientation 3) f hf h0 1
  have e1 : r 1 = R := by simp [r, Real.smoothTransition.one_of_one_le le_rfl]
  convert this using 1
  ext x
  simp only [f, e1]
  rfl

end Lasagna.GlTwo

end
