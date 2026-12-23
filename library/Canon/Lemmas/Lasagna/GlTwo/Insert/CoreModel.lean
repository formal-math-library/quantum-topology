/-
The model map of the four-space round a cap into which a ball is glued.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.GlueInverse
import Canon.Lemmas.Lasagna.GlTwo.Twist.Radial
import Canon.Lemmas.Lasagna.GlTwo.Twist.Squeeze
import Canon.Lemmas.Manifold.GermExtension

/-!
# The model of the core of an insertion

The gluing map carries space-time into the cap over a cone point.  We construct a positive
diffeomorphism of four-space, the inverse squeeze far away, that takes the glued space-time near
the upper axis to the view of the ball by `spaceToBall`: exactly near the centre of the ball, and
up to a factor at least `1` in the directions of a small cap, which are all met there.

The inverse squeeze, cut off near the origin, already has the right directions high above.  On the
axis it is joined to the wanted germ by straight segments, and isotopy extension along a segment
of the axis gives the map.

## Main results

* `Lasagna.GlTwo.exists_coreModel`: the map.
-/

open Set Filter Function Metric Real
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-! ### Coordinates -/

/-- The point with horizontal part `a` times the mirror image of `x` and height `b`. -/
private def axial (a b : ℝ) (x : R3) : E4 := spaceTime.symm (a • Knot.mirrorMap x, b)

private theorem axial_apply (a b : ℝ) (x : R3) :
    axial a b x = !₂[a * x 0, a * x 1, -(a * x 2), b] := by
  rw [axial, spaceTime_symm_apply]
  simp [Knot.mirrorMap_apply]

private theorem smul_axial (r a b : ℝ) (x : R3) :
    r • axial a b x = axial (r * a) (r * b) x := by
  rw [axial, axial, ← map_smul, Prod.smul_mk, smul_smul, smul_eq_mul]

private theorem add_axial (a a' b b' : ℝ) (x : R3) :
    axial a b x + axial a' b' x = axial (a + a') (b + b') x := by
  rw [axial, axial, axial, ← map_add, Prod.mk_add_mk, add_smul]

private theorem axial_inj {a a' b b' : ℝ} {x x' : R3} (h : axial a b x = axial a' b' x') :
    a • x = a' • x' ∧ b = b' := by
  have e := spaceTime.symm.injective h
  rw [Prod.mk.injEq, ← map_smul, ← map_smul] at e
  exact ⟨Knot.mirrorMap.injective e.1, e.2⟩

private theorem norm_axial_zero (a b : ℝ) : ‖axial a b 0‖ = |b| := by
  rw [← abs_norm, ← sq_eq_sq_iff_abs_eq_abs, Knot.norm_sq_eq_sum_four, axial_apply]
  simp

/-- The height of the model of the ball over the axis, against the pressed time. -/
private def ballHeight (x : R3) (p : ℝ) : ℝ :=
  (‖x‖ ^ 2 + p ^ 2 - 1) / (‖x‖ ^ 2 + (1 - p) ^ 2)

/-- Its horizontal factor. -/
private def ballWidth (x : R3) (p : ℝ) : ℝ := 2 / (‖x‖ ^ 2 + (1 - p) ^ 2)

private theorem ballDenom_pos (w : R3 × ℝ) : 0 < ‖w.1‖ ^ 2 + (1 - pressTime w.2) ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (by nlinarith [pressTime_nonpos w.2])

private theorem spaceToBall_eq (w : R3 × ℝ) : spaceToBall w =
    axial (ballWidth w.1 (pressTime w.2)) (ballHeight w.1 (pressTime w.2)) w.1 := by
  have hD := norm_spaceTime_symm_sub_pole_sq (Knot.mirrorMap w.1, pressTime w.2)
  rw [norm_mirrorMap] at hD
  have hne := (ballDenom_pos w).ne'
  rw [spaceToBall, lowerToBall, TopManifold.inversion, neg_neg, ← sub_eq_add_neg, hD, axial_apply,
    spaceTime_symm_apply, ballWidth, ballHeight,
    show (pressTime w.2 - 1) ^ 2 = (1 - pressTime w.2) ^ 2 by ring]
  ext i
  fin_cases i <;> simp [Pole.pole, Knot.mirrorMap_apply]
  field_simp
  ring

private theorem skyPoint_eq_axial (y : R3) : (skyPoint y : E4) =
    axial (2 / (‖y‖ ^ 2 + 1)) ((‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1)) y := by
  rw [skyPoint, Knot.stereoInv_coe, Knot.stereoVec, axial_apply, norm_mirrorMap]
  ext i
  fin_cases i <;> simp [Knot.mirrorMap_apply] <;> ring

private theorem skyPoint_zero : (skyPoint 0 : E4) = axial 2 (-1) 0 := by
  simp [skyPoint_eq_axial]

/-! ### The times -/

private theorem deriv_smoothTransition_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    deriv smoothTransition r = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => by
    rw [smoothTransition.zero_of_nonpos hr]
    exact smoothTransition.nonneg s)

private theorem deriv_pressTime_of_nonneg {t : ℝ} (ht : 0 ≤ t) : deriv pressTime t = 0 :=
  IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => by
    rw [pressTime_of_nonneg ht]
    exact pressTime_nonpos s)

private theorem pressTime_neg_two_lt : pressTime (-2) < -1 := by
  have h : (1 / 2 : ℝ) < Real.exp (-(1 / 2)) :=
    lt_of_eq_of_lt (by norm_num) (Real.add_one_lt_exp (by norm_num))
  rw [pressTime, expNegInvGlue, if_neg (by norm_num)]
  norm_num at h ⊢
  linarith

private theorem neg_one_lt_pressTime {t : ℝ} (ht : -1 ≤ t) : -1 < pressTime t := by
  rcases lt_or_ge t 0 with h | h
  · refine lt_of_lt_of_le ?_ (strictMonoOn_pressTime.monotoneOn (show (-1 : ℝ) < 0 by norm_num) h ht)
    rw [pressTime, expNegInvGlue, if_neg (by norm_num)]
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    norm_num at this ⊢
  · simp [pressTime_of_nonneg h]

private theorem neg_two_lt_of_neg_one_le_pressTime {t : ℝ} (h : -1 ≤ pressTime t) : -2 < t := by
  by_contra ht
  rw [not_lt] at ht
  linarith [strictMonoOn_pressTime.monotoneOn (show t < 0 by linarith) (show (-2 : ℝ) < 0 by norm_num)
    ht, pressTime_neg_two_lt]

/-- The rise of the height past the height `-1`: increasing, and the height itself from `3/4`. -/
private def coreRise (t : ℝ) : ℝ :=
  smoothTransition (4 * (t + 1)) *
    ((1 - smoothTransition (4 * t - 2)) * ((t + 4) / 16) + smoothTransition (4 * t - 2) * t)

private theorem contDiff_coreRise : ContDiff ℝ ∞ coreRise := by
  have h : ContDiff ℝ ∞ fun t : ℝ => smoothTransition (4 * (t + 1)) :=
    smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))
  exact h.mul (((contDiff_const.sub (smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))).mul
      ((contDiff_id.add contDiff_const).div_const _)).add ((smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul contDiff_id))

private theorem coreRise_of_le {t : ℝ} (ht : t ≤ -1) : coreRise t = 0 := by
  rw [coreRise, smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private theorem coreRise_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : coreRise t = t := by
  rw [coreRise, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith)]
  ring

private theorem riseLine_pos {t : ℝ} (ht : -1 ≤ t) :
    0 < (1 - smoothTransition (4 * t - 2)) * ((t + 4) / 16) + smoothTransition (4 * t - 2) * t := by
  rcases le_or_gt t (1 / 2) with h | h
  · rw [smoothTransition.zero_of_nonpos (by linarith : 4 * t - 2 ≤ 0)]
    linarith
  · have h0 := smoothTransition.nonneg (4 * t - 2)
    have h1 := smoothTransition.le_one (4 * t - 2)
    rcases h0.eq_or_lt with e | e
    · rw [← e]; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (show (0 : ℝ) ≤ (t + 4) / 16 by linarith)]

private theorem coreRise_nonneg (t : ℝ) : 0 ≤ coreRise t := by
  rcases le_or_gt t (-1) with h | h
  · rw [coreRise_of_le h]
  · exact mul_nonneg (smoothTransition.nonneg _) (riseLine_pos h.le).le

private theorem coreRise_le_one {t : ℝ} (ht : t ≤ 3 / 4) : coreRise t ≤ 1 := by
  rcases le_or_gt t (-1) with h | h
  · rw [coreRise_of_le h]; norm_num
  · refine mul_le_one₀ (smoothTransition.le_one _) (riseLine_pos h.le).le ?_
    nlinarith [smoothTransition.nonneg (4 * t - 2), smoothTransition.le_one (4 * t - 2)]

private theorem deriv_coreRise_pos {t : ℝ} (ht : -1 < t) : 0 < deriv coreRise t := by
  have hσ : ∀ r, HasDerivAt smoothTransition (deriv smoothTransition r) r := fun r =>
    (smoothTransition.contDiff.differentiable (n := ∞) (by simp) r).hasDerivAt
  have hd : ∀ r, 0 ≤ deriv smoothTransition r := fun r => smoothTransition.monotone.deriv_nonneg
  have hA : HasDerivAt (fun t => smoothTransition (4 * (t + 1)))
      (4 * deriv smoothTransition (4 * (t + 1))) t :=
    (HasDerivAt.comp (h := fun t : ℝ => 4 * (t + 1)) t (hσ _)
      (((hasDerivAt_id' t).add_const (1 : ℝ)).const_mul 4)).congr_deriv (by ring)
  have hC : HasDerivAt (fun t => smoothTransition (4 * t - 2))
      (4 * deriv smoothTransition (4 * t - 2)) t :=
    (HasDerivAt.comp (h := fun t : ℝ => 4 * t - 2) t (hσ _)
      (((hasDerivAt_id' t).const_mul 4).sub_const 2)).congr_deriv (by ring)
  have hB := ((hC.const_sub 1).mul (((hasDerivAt_id' t).add_const 4).div_const 16)).add
    (hC.mul (hasDerivAt_id' t))
  have h' : HasDerivAt coreRise _ t := hA.mul hB
  rw [h'.deriv]
  have hpos : 0 < smoothTransition (4 * (t + 1)) := smoothTransition.pos_of_pos (by linarith)
  have hedge : 0 ≤ 4 * deriv smoothTransition (4 * t - 2) * (t - (t + 4) / 16) := by
    rcases le_or_gt t (1 / 2) with h | h
    · rw [deriv_smoothTransition_of_nonpos (by linarith : 4 * t - 2 ≤ 0)]
      simp
    · exact mul_nonneg (mul_nonneg (by norm_num) (hd _)) (by linarith)
  refine add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg (by norm_num) (hd _)) (riseLine_pos ht.le).le) (mul_pos hpos ?_)
  nlinarith [smoothTransition.nonneg (4 * t - 2), smoothTransition.le_one (4 * t - 2)]

private theorem deriv_coreRise_of_le {t : ℝ} (ht : t ≤ -1) : deriv coreRise t = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => by
    rw [coreRise_of_le ht]; exact coreRise_nonneg s)

/-- The factor by which the wanted map lengthens the view of the ball. -/
private def coreFactor (w : R3 × ℝ) : ℝ :=
  (1 + coreRise w.2 / 4) * √(1 + smoothTransition (4 * w.2 - 2) * ‖w.1‖ ^ 2)

private theorem one_le_coreFactor (w : R3 × ℝ) : 1 ≤ coreFactor w :=
  one_le_mul_of_one_le_of_one_le (by linarith [coreRise_nonneg w.2])
    (Real.one_le_sqrt.2 (by nlinarith [smoothTransition.nonneg (4 * w.2 - 2), sq_nonneg ‖w.1‖]))

private theorem coreFactor_of_le {w : R3 × ℝ} (hw : w.2 ≤ -1) : coreFactor w = 1 := by
  rw [coreFactor, coreRise_of_le hw, smoothTransition.zero_of_nonpos (by linarith)]
  simp

/-- The wanted germ. -/
private def coreGerm (w : R3 × ℝ) : E4 := coreFactor w • spaceToBall w

private theorem contDiff_coreFactor : ContDiff ℝ ∞ coreFactor :=
  (contDiff_const.add ((contDiff_coreRise.comp contDiff_snd).div_const 4)).mul
    ((contDiff_const.add ((smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_snd).sub contDiff_const)).mul (contDiff_fst.norm_sq ℝ))).sqrt
        fun _ => (add_pos_of_pos_of_nonneg one_pos
          (mul_nonneg (smoothTransition.nonneg _) (sq_nonneg _))).ne')

private theorem contDiff_coreGerm : ContDiff ℝ ∞ coreGerm :=
  contDiff_coreFactor.smul contDiff_spaceToBall

/-- The height of the germ over the axis, downwards. -/
private def axisGerm (t : ℝ) : ℝ := (1 + coreRise t / 4) * (2 / (1 - pressTime t) - 1)

private theorem coreGerm_eq (w : R3 × ℝ) : coreGerm w =
    axial (coreFactor w * ballWidth w.1 (pressTime w.2))
      (coreFactor w * ballHeight w.1 (pressTime w.2)) w.1 := by
  rw [coreGerm, spaceToBall_eq, smul_axial]

private theorem coreGermHeight_axis (t : ℝ) :
    coreFactor (0, t) * ballHeight 0 (pressTime t) = -axisGerm t := by
  have h : 1 - pressTime t ≠ 0 := by linarith [pressTime_nonpos t]
  simp only [coreFactor, axisGerm, ballHeight, norm_zero]
  norm_num
  field_simp
  ring

private theorem coreGerm_axis (t : ℝ) : coreGerm (0, t) = axisGerm t • (skyPoint 0 : E4) := by
  rw [coreGerm_eq, skyPoint_zero, smul_axial, coreGermHeight_axis, mul_neg, mul_one]
  simp [axial]

private theorem contDiff_axisGerm : ContDiff ℝ ∞ axisGerm :=
  (contDiff_const.add (contDiff_coreRise.div_const 4)).mul ((contDiff_const.div
    (contDiff_const.sub contDiff_pressTime) fun t => by linarith [pressTime_nonpos t]).sub
      contDiff_const)

private theorem deriv_axisGerm_pos (t : ℝ) : 0 < deriv axisGerm t := by
  have h1 : 0 < 1 - pressTime t := by linarith [pressTime_nonpos t]
  have hp := (contDiff_pressTime.differentiable (by simp) t).hasDerivAt
  have hr := (contDiff_coreRise.differentiable (by simp) t).hasDerivAt
  have h : HasDerivAt axisGerm _ t := ((hr.div_const 4).const_add 1).mul
    (((hasDerivAt_const t (2 : ℝ)).div (hp.const_sub 1) h1.ne').sub_const 1)
  rw [h.deriv]
  have hm : 0 < 1 + coreRise t / 4 := by linarith [coreRise_nonneg t]
  rcases le_or_gt 0 t with ht | ht
  · rw [deriv_pressTime_of_nonneg ht, pressTime_of_nonneg ht]
    have := deriv_coreRise_pos (show -1 < t by linarith)
    simp
    linarith
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_pressTime ht
    rw [hcd.deriv]
    have hk : 0 ≤ deriv coreRise t / 4 * (2 / (1 - pressTime t) - 1) := by
      rcases le_or_gt t (-1) with h' | h'
      · simp [deriv_coreRise_of_le h']
      · refine mul_nonneg (div_nonneg (deriv_coreRise_pos h').le (by norm_num)) ?_
        rw [sub_nonneg, le_div_iff₀ h1]
        linarith [neg_one_lt_pressTime h'.le]
    refine add_pos_of_nonneg_of_pos hk (mul_pos hm ?_)
    have : 0 < 2 * c / (1 - pressTime t) ^ 2 := by positivity
    linarith [show (0 * (1 - pressTime t) - 2 * -c) / (1 - pressTime t) ^ 2 =
      2 * c / (1 - pressTime t) ^ 2 by ring]

private theorem abs_axisGerm_le {t : ℝ} (ht : t ≤ 3 / 4) : |axisGerm t| ≤ 2 := by
  have h1 : 1 ≤ 1 - pressTime t := by linarith [pressTime_nonpos t]
  have h2 : 2 / (1 - pressTime t) ≤ 2 := div_le_self zero_le_two h1
  have h3 : 0 < 2 / (1 - pressTime t) := by positivity
  rw [axisGerm, abs_mul, abs_of_nonneg (show 0 ≤ 1 + coreRise t / 4 by
    linarith [coreRise_nonneg t])]
  have h4 : |2 / (1 - pressTime t) - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith [coreRise_le_one ht, coreRise_nonneg t, abs_nonneg (2 / (1 - pressTime t) - 1)]

/-! ### The inverse squeeze in the cap -/

/-- The inverse squeeze, cut off near the origin. -/
private def coreBack : E4 → E4 := sphereWise fun r => (squeeze (8 * r - 1)).symm

/-- Its inverse. -/
private def coreFore : E4 → E4 := sphereWise fun r => squeeze (8 * r - 1)

private theorem coreFore_coreBack (v : E4) : coreFore (coreBack v) = v :=
  sphereWise_apply_symm (fun r => squeeze (8 * r - 1)) v

private theorem coreBack_coreFore (v : E4) : coreBack (coreFore v) = v :=
  sphereWise_symm_apply (fun r => squeeze (8 * r - 1)) v

private theorem contDiff_sphereWise_late (G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => G q.1 q.2)
    (h0 : ∀ r ≤ 0, ∀ x, G r x = x) : ContDiff ℝ ∞ (sphereWise fun r => G (8 * r - 1)) := by
  refine contDiff_iff_contDiffAt.2 fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : E4) (show (0 : ℝ) < 1 / 8 by norm_num)] with y hy
    exact sphereWise_of_eq_id _ fun ξ => h0 _ (by linarith [mem_ball_zero_iff.1 hy]) ξ
  · have ht : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun q : (ℝ × ℝ) × S3 => (8 * q.1.2 - 1, q.2) :=
      (((contDiff_const.mul contDiff_snd).sub contDiff_const).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd
    have h := contDiffAt_sphereWise (P := ℝ) (G := fun _ r => G (8 * r - 1))
      ((hG.comp ht).congr fun _ => rfl) (p := 0) hv
    exact (h.comp v ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffAt :)

private theorem contDiff_coreFore : ContDiff ℝ ∞ coreFore :=
  contDiff_sphereWise_late squeeze contMDiff_squeeze fun _ hr => squeeze_of_nonpos hr

private theorem contDiff_coreBack : ContDiff ℝ ∞ coreBack :=
  contDiff_sphereWise_late (fun r => (squeeze r).symm) contMDiff_squeeze_symm fun r hr x => by
    conv_lhs => rw [← squeeze_of_nonpos hr x]
    exact (squeeze r).symm_apply_apply x

private theorem squeeze_late {r : ℝ} (hr : 1 / 4 ≤ r) : squeeze (8 * r - 1) = squeeze 1 :=
  Diffeomorph.ext fun x => squeeze_of_one_le (by linarith) x

private theorem coreBack_of_le {v : E4} (hv : 4 ≤ ‖v‖) :
    coreBack v = sphereWise (fun _ => (squeeze 1).symm) v := by
  simp only [coreBack, sphereWise, squeeze_late (show 1 / 4 ≤ ‖v‖ by linarith)]

private theorem det_fderiv_coreBack_pos (v : E4) : 0 < (fderiv ℝ coreBack v).det := by
  have hne : ∀ w, (fderiv ℝ coreBack w).det ≠ 0 := fun w h => by
    have hid : (fderiv ℝ coreFore (coreBack w)).comp (fderiv ℝ coreBack w) =
        ContinuousLinearMap.id ℝ E4 := by
      rw [← fderiv_comp w (contDiff_coreFore.differentiable (by simp) _)
        (contDiff_coreBack.differentiable (by simp) _),
        show coreFore ∘ coreBack = id from funext coreFore_coreBack, fderiv_id]
    have := congrArg ContinuousLinearMap.det hid
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_id] at this h
    rw [h, mul_zero] at this
    exact zero_ne_one this
  have hc : Continuous fun w => (fderiv ℝ coreBack w).det :=
    ContinuousLinearMap.continuous_det.comp (contDiff_coreBack.continuous_fderiv (by simp))
  have h0 : (fderiv ℝ coreBack 0).det = 1 := by
    have e : coreBack =ᶠ[𝓝 0] id := by
      filter_upwards [ball_mem_nhds (0 : E4) (show (0 : ℝ) < 1 / 8 by norm_num)] with y hy
      exact sphereWise_of_eq_id _ fun ξ => by
        conv_lhs => rw [← squeeze_of_nonpos
          (show 8 * ‖y‖ - 1 ≤ 0 by linarith [mem_ball_zero_iff.1 hy]) ξ]
        exact (squeeze _).symm_apply_apply ξ
    rw [e.fderiv_eq, fderiv_id]
    simp [ContinuousLinearMap.det]
  by_contra hle
  obtain ⟨w, hw⟩ := intermediate_value_univ₂ (a := v) (b := 0) hc continuous_const
    (not_lt.1 hle) (h0 ▸ zero_le_one)
  exact hne w hw

/-- The inverse squeeze of a point of the glued space-time. -/
private def capPoint (w : R3 × ℝ) : E4 :=
  coreBack (spaceTime.symm (glueMap 0 1 (1 / 4) w))

/-- Its inverse. -/
private def capInv (v : E4) : R3 × ℝ := glueInv 0 1 (1 / 4) (spaceTime (coreFore v))

private theorem capInv_capPoint (w : R3 × ℝ) : capInv (capPoint w) = w := by
  rw [capInv, capPoint, coreFore_coreBack, ContinuousLinearEquiv.apply_symm_apply,
    glueInv_glueMap one_pos (by norm_num) (by norm_num)]

private theorem capPoint_capInv (v : E4) : capPoint (capInv v) = v := by
  rw [capInv, capPoint, glueMap_glueInv one_pos (by norm_num) (by norm_num),
    ContinuousLinearEquiv.symm_apply_apply, coreBack_coreFore]

private theorem contDiff_capPoint : ContDiff ℝ ∞ capPoint :=
  contDiff_coreBack.comp (spaceTime.symm.contDiff.comp (contDiff_glueMap contDiff_const
    contDiff_const contDiff_const (fun _ => by norm_num) contDiff_id))

private theorem contDiff_capInv : ContDiff ℝ ∞ capInv :=
  contDiff_glueInv contDiff_const contDiff_const contDiff_const (fun _ => one_pos)
    (fun _ => by norm_num) (spaceTime.contDiff.comp contDiff_coreFore)

/-- The slope of a glued point seen from the origin, over the horizontal coordinate. -/
private def capSlope (t : ℝ) : ℝ := glueSpread (1 / 4) t / 4 / (1 + t / 4)

/-- The distance of a glued point from the origin. -/
private def capNorm (w : R3 × ℝ) : ℝ := ‖spaceTime.symm (glueMap 0 1 (1 / 4) w)‖

private theorem glueMap_zero_one (w : R3 × ℝ) :
    glueMap 0 1 (1 / 4) w = ((glueSpread (1 / 4) w.2 / 4) • w.1, 1 + w.2 / 4) := by
  refine Prod.ext ?_ ?_
  · simp only [glueMap, Prod.fst_zero, zero_add]
    congr 1
    ring
  · simp only [glueMap, Prod.snd_zero]
    ring

private theorem le_capNorm (w : R3 × ℝ) : 1 + w.2 / 4 ≤ capNorm w := by
  refine le_trans (le_abs_self _) (abs_le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [capNorm, glueMap_zero_one, spaceTime_symm_apply, Knot.norm_sq_eq_sum_four]
  simp
  positivity

private theorem capPoint_eq {w : R3 × ℝ} (ht : -3 ≤ w.2) (hx : ‖capSlope w.2 • w.1‖ ≤ 1) :
    capPoint w = capNorm w • (skyPoint (capSlope w.2 • w.1) : E4) := by
  have hT : 0 < 1 + w.2 / 4 := by linarith
  have hN : 1 / 4 ≤ capNorm w := le_trans (by linarith) (le_capNorm w)
  set v := spaceTime.symm (glueMap 0 1 (1 / 4) w)
  have hdir : ‖v‖⁻¹ • v = (upPoint (Knot.mirrorMap (capSlope w.2 • w.1)) : E4) := by
    simp only [v, glueMap_zero_one]
    rw [inv_norm_smul_spaceTime_symm _ hT, capSlope, smul_smul, div_eq_inv_mul _ (1 + w.2 / 4)]
  have hv : v = capNorm w • (upPoint (Knot.mirrorMap (capSlope w.2 • w.1)) : E4) := by
    rw [← hdir, show capNorm w = ‖v‖ from rfl,
      smul_inv_smul₀ (show ‖v‖ ≠ 0 from ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hN).ne')]
  rw [capPoint, show spaceTime.symm (glueMap 0 1 (1 / 4) w) = v from rfl, hv, coreBack,
    sphereWise_smul _ (lt_of_lt_of_le (by norm_num) hN), squeeze_late hN,
    ← squeeze_stereoInv (by rwa [norm_mirrorMap]), Diffeomorph.symm_apply_apply, skyPoint]

private theorem capPoint_eq_axial {w : R3 × ℝ} (ht : -3 ≤ w.2)
    (hx : ‖capSlope w.2 • w.1‖ ≤ 1) : capPoint w =
      axial (capNorm w * (2 / (‖capSlope w.2 • w.1‖ ^ 2 + 1)) * capSlope w.2)
        (capNorm w * ((‖capSlope w.2 • w.1‖ ^ 2 - 1) / (‖capSlope w.2 • w.1‖ ^ 2 + 1))) w.1 := by
  rw [capPoint_eq ht hx, skyPoint_eq_axial, smul_axial]
  simp only [axial, map_smul, smul_smul]

private theorem capNorm_axis {t : ℝ} (ht : -4 ≤ t) : capNorm (0, t) = 1 + t / 4 := by
  rw [capNorm, glueMap_zero_one, smul_zero]
  have h := norm_axial_zero 1 (1 + t / 4)
  rw [axial, map_zero, smul_zero, abs_of_nonneg (by linarith)] at h
  exact h

private theorem capPoint_axis {t : ℝ} (ht : -3 ≤ t) :
    capPoint (0, t) = (1 + t / 4) • (skyPoint 0 : E4) := by
  rw [capPoint_eq (w := (0, t)) ht (by simp), smul_zero, capNorm_axis (by linarith)]

private theorem capPoint_eq_coreGerm {w : R3 × ℝ} (ht : 3 / 4 ≤ w.2) (hx : ‖w.1‖ ≤ 1) :
    capPoint w = coreGerm w := by
  have hs : capSlope w.2 = 1 := by
    rw [capSlope, glueSpread_of_ge ht]
    field_simp
  have hN : capNorm w = (1 + w.2 / 4) * √(1 + ‖w.1‖ ^ 2) := by
    have e : spaceTime.symm (glueMap 0 1 (1 / 4) w) =
        (1 + w.2 / 4) • spaceTime.symm (Knot.mirrorMap (Knot.mirrorMap w.1), (1 : ℝ)) := by
      have hmm : Knot.mirrorMap (Knot.mirrorMap w.1) = w.1 := by
        simp only [Knot.mirrorMap_apply]
        ext i
        fin_cases i <;> simp
      rw [glueMap_zero_one, glueSpread_of_ge ht, hmm, ← map_smul, Prod.smul_mk, smul_eq_mul,
        mul_one]
      congr 3
      field_simp
    rw [capNorm, e, norm_smul, norm_mirror_one, norm_mirrorMap, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  rw [capPoint_eq (by linarith) (by rwa [hs, one_smul]), hs, one_smul, hN, coreGerm,
    spaceToBall_of_nonneg (by linarith), coreFactor, coreRise_of_ge ht,
    smoothTransition.one_of_one_le (by linarith), one_mul]
  rfl

/-! ### The straight segments between the two germs along the axis -/

/-- A map that is axial round a point of the axis, with nonzero width and moving height there, has
injective differential. -/
private theorem injective_fderiv_of_axial {F : R3 × ℝ → E4} {A B : R3 × ℝ → ℝ} {t : ℝ} {d : ℝ}
    (hF : F =ᶠ[𝓝 ((0 : R3), t)] fun w => axial (A w) (B w) w.1)
    (hA : DifferentiableAt ℝ A (0, t)) (hB : DifferentiableAt ℝ B (0, t)) (hA0 : A (0, t) ≠ 0)
    (hd : HasDerivAt (fun s => B (0, s)) d t) (hd0 : d ≠ 0) :
    Injective (fderiv ℝ F (0, t)) := by
  set M : R3 →L[ℝ] R3 := (Knot.mirrorMap : R3 →L[ℝ] R3)
  have h := ((spaceTime.symm : R3 × ℝ →L[ℝ] E4).hasFDerivAt.comp ((0 : R3), t)
    (((hA.hasFDerivAt.smul ((M.hasFDerivAt (x := (0 : R3))).comp ((0 : R3), t) hasFDerivAt_fst))).prodMk
      hB.hasFDerivAt)).congr_of_eventuallyEq hF
  rw [h.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  simp [M] at hv
  obtain ⟨h1, h2⟩ := hv
  have hx : v.1 = 0 := (h1.resolve_left hA0)
  have hd' : d = fderiv ℝ B (0, t) (0, 1) :=
    hd.unique (hB.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t (0 : R3)).prodMk (hasDerivAt_id' t)))
  have hv2 : v = v.2 • ((0 : R3), (1 : ℝ)) := Prod.ext (by simp [hx]) (by simp)
  rw [hv2, map_smul, ← hd', smul_eq_mul] at h2
  exact Prod.ext hx ((mul_eq_zero.1 h2).resolve_right hd0)

/-- The straight segments from the inverse squeeze to the wanted germ. -/
private def coreStep (s : ℝ) (v : E4) : E4 := (1 - s) • v + s • coreGerm (capInv v)

private theorem coreStep_axis (s : ℝ) {t : ℝ} (ht : -3 ≤ t) :
    coreStep s (capPoint (0, t)) = ((1 - s) * (1 + t / 4) + s * axisGerm t) • (skyPoint 0 : E4) := by
  rw [coreStep, capInv_capPoint, capPoint_axis ht, coreGerm_axis, smul_smul, smul_smul, add_smul]

private theorem bijective_fderiv_coreStep {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : -3 < t) :
    Bijective (fderiv ℝ (coreStep s) (capPoint (0, t))) := by
  set A : R3 × ℝ → ℝ := fun w =>
    capNorm w * (2 / (‖capSlope w.2 • w.1‖ ^ 2 + 1)) * capSlope w.2
  set B : R3 × ℝ → ℝ := fun w =>
    capNorm w * ((‖capSlope w.2 • w.1‖ ^ 2 - 1) / (‖capSlope w.2 • w.1‖ ^ 2 + 1))
  have hT : 0 < 1 + t / 4 := by linarith
  have hsl : ContDiffAt ℝ ∞ (fun w : R3 × ℝ => capSlope w.2) (0, t) := by
    have h1 : ContDiff ℝ ∞ fun w : R3 × ℝ => glueSpread (1 / 4) w.2 :=
      contDiff_glueSpread contDiff_const (fun _ => by norm_num) contDiff_snd
    exact (h1.div_const 4).contDiffAt.div
      (contDiffAt_const.add (contDiffAt_snd.div_const 4)) hT.ne'
  have hN : ContDiffAt ℝ ∞ capNorm (0, t) :=
    ((spaceTime.symm.contDiff.comp (contDiff_glueMap contDiff_const contDiff_const contDiff_const
      (fun _ => by norm_num) contDiff_id)).contDiffAt).norm ℝ
        (norm_pos_iff.1 (show 0 < capNorm (0, t) by rw [capNorm_axis (by linarith)]; exact hT))
  have hq : ContDiffAt ℝ ∞ (fun w : R3 × ℝ => ‖capSlope w.2 • w.1‖ ^ 2) (0, t) :=
    (hsl.smul contDiffAt_fst).norm_sq ℝ
  have hq0 : ∀ w : R3 × ℝ, ‖capSlope w.2 • w.1‖ ^ 2 + 1 ≠ 0 := fun w => by positivity
  have hA : DifferentiableAt ℝ A (0, t) :=
    ((hN.mul (contDiffAt_const.div (hq.add contDiffAt_const) (hq0 _))).mul hsl).differentiableAt
      (by simp)
  have hB : DifferentiableAt ℝ B (0, t) :=
    (hN.mul ((hq.sub contDiffAt_const).div (hq.add contDiffAt_const) (hq0 _))).differentiableAt
      (by simp)
  have hD : ∀ w : R3 × ℝ, ‖w.1‖ ^ 2 + (1 - pressTime w.2) ^ 2 ≠ 0 := fun w => (ballDenom_pos w).ne'
  have hp : ContDiff ℝ ∞ fun w : R3 × ℝ => pressTime w.2 := contDiff_pressTime.comp contDiff_snd
  have hden : ContDiff ℝ ∞ fun w : R3 × ℝ => ‖w.1‖ ^ 2 + (1 - pressTime w.2) ^ 2 :=
    (contDiff_fst.norm_sq ℝ).add ((contDiff_const.sub hp).pow 2)
  have hA' : DifferentiableAt ℝ
      (fun w : R3 × ℝ => coreFactor w * ballWidth w.1 (pressTime w.2)) (0, t) :=
    (contDiff_coreFactor.mul (contDiff_const.div hden hD)).differentiable (by simp) _
  have hB' : DifferentiableAt ℝ
      (fun w : R3 × ℝ => coreFactor w * ballHeight w.1 (pressTime w.2)) (0, t) :=
    (contDiff_coreFactor.mul ((((contDiff_fst.norm_sq ℝ).add (hp.pow 2)).sub contDiff_const).div
      hden hD)).differentiable (by simp) _
  have hU : ∀ᶠ w in 𝓝 ((0 : R3), t), -3 ≤ w.2 ∧ ‖capSlope w.2 • w.1‖ ≤ 1 :=
    (continuous_snd.continuousAt.eventually (Ici_mem_nhds ht)).and
      ((hsl.smul contDiffAt_fst).continuousAt.norm.eventually (Iic_mem_nhds (by simp)))
  -- the mixed map round the point of the axis
  have key : ∀ r ∈ Icc (0 : ℝ) 1,
      Injective (fderiv ℝ (fun w => (1 - r) • capPoint w + r • coreGerm w) (0, t)) := by
    intro r hr
    refine injective_fderiv_of_axial
      (A := fun w => (1 - r) * A w + r * (coreFactor w * ballWidth w.1 (pressTime w.2)))
      (B := fun w => (1 - r) * B w + r * (coreFactor w * ballHeight w.1 (pressTime w.2)))
      (d := -((1 - r) * (1 / 4) + r * deriv axisGerm t)) ?_
      ((hA.const_mul _).add (hA'.const_mul _)) ((hB.const_mul _).add (hB'.const_mul _)) ?_ ?_ ?_
    · filter_upwards [hU] with w hw
      rw [capPoint_eq_axial hw.1 hw.2, coreGerm_eq, smul_axial, smul_axial, add_axial]
    · have h1 : 0 < A (0, t) := by
        simp only [A, capNorm_axis (show -4 ≤ t by linarith), smul_zero, norm_zero]
        norm_num
        exact mul_pos (mul_pos hT two_pos) (div_pos (div_pos
          (glueSpread_pos (by norm_num) (by norm_num) t) (by norm_num)) hT)
      have h2 : 0 < coreFactor (0, t) * ballWidth 0 (pressTime t) :=
        mul_pos (lt_of_lt_of_le one_pos (one_le_coreFactor _))
          (div_pos two_pos (ballDenom_pos (0, t)))
      rcases hr.1.eq_or_lt with e | e
      · subst e; simpa using h1.ne'
      · exact (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hr.2]) h1.le) (mul_pos e h2)).ne'
    · have h1 : HasDerivAt (fun s : ℝ => -((1 - r) * (1 + s / 4) + r * axisGerm s))
          (-((1 - r) * (1 / 4) + r * deriv axisGerm t)) t :=
        ((((hasDerivAt_id' t).div_const 4).const_add 1).const_mul (1 - r) |>.add
          ((contDiff_axisGerm.differentiable (by simp) t).hasDerivAt.const_mul r)).neg
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ici_mem_nhds ht] with s hs
      simp only [B, capNorm_axis (show -4 ≤ s by linarith [show -3 ≤ s from hs]),
        coreGermHeight_axis, smul_zero, norm_zero]
      ring
    · rw [neg_ne_zero]
      rcases hr.1.eq_or_lt with e | e
      · subst e; norm_num
      · exact (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hr.2]) (by norm_num))
          (mul_pos e (deriv_axisGerm_pos t))).ne'
  have hd0 := contDiff_capPoint.differentiable (by simp) ((0 : R3), t)
  have hinj0 : Injective (fderiv ℝ capPoint (0, t)) := by
    simpa using key 0 ⟨le_rfl, zero_le_one⟩
  have hsurj0 : Surjective (fderiv ℝ capPoint (0, t)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ capPoint ((0 : R3), t)).toLinearMap) (by simp)).1 hinj0
  have hstep : ContDiff ℝ ∞ (coreStep s) :=
    (contDiff_id.const_smul _).add ((contDiff_coreGerm.comp contDiff_capInv).const_smul _)
  have hcomp : coreStep s ∘ capPoint = fun w => (1 - s) • capPoint w + s • coreGerm w :=
    funext fun w => by simp [coreStep, capInv_capPoint]
  have hinj : Injective (fderiv ℝ (coreStep s) (capPoint (0, t))) := fun a b hab => by
    obtain ⟨a', rfl⟩ := hsurj0 a
    obtain ⟨b', rfl⟩ := hsurj0 b
    have h := key s hs
    rw [← hcomp, fderiv_comp _ (hstep.differentiable (by simp) _) hd0] at h
    exact congrArg _ (h hab)
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (coreStep s) (capPoint ((0 : R3), t))).toLinearMap)).1 hinj⟩

/-- The straight segments are realised by a diffeomorphism after the inverse squeeze. -/
private theorem exists_coreMap : ∃ (H Hi : E4 → E4) (δ : ℝ), ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ Hi ∧
    (∀ v, Hi (H v) = v) ∧ (∀ v, H (Hi v) = v) ∧ (∀ v, 0 < (fderiv ℝ H v).det) ∧
    (∀ v, 3 ≤ ‖v‖ → H v = v) ∧ 0 < δ ∧ δ ≤ 1 ∧
    ∀ w : R3 × ℝ, -2 ≤ w.2 → ‖w.1‖ < δ → H (capPoint w) = coreGerm w := by
  set K := capPoint '' ({(0 : R3)} ×ˢ Icc (-2 : ℝ) 8)
  set V := capInv ⁻¹' {w : R3 × ℝ | 3 / 4 < w.2 ∧ ‖w.1‖ < 1}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_fst.norm continuous_const) |>.preimage contDiff_capInv.continuous
  have hf : ContDiffOn ℝ ∞ (uncurry coreStep) (univ ×ˢ univ) :=
    (((contDiff_const.sub contDiff_fst).smul contDiff_snd).add (contDiff_fst.smul
      (contDiff_coreGerm.comp (contDiff_capInv.comp contDiff_snd)))).contDiffOn
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ := Manifold.exists_supportedFamily_extending
    (f := coreStep) (K := K) (V := V) (O := ball 0 3)
    ((isCompact_singleton.prod isCompact_Icc).image contDiff_capPoint.continuous) isOpen_univ
    (subset_univ _) hf (fun y _ => by simp [coreStep]) isOpen_ball hV
    (fun s y hy => by
      obtain ⟨⟨ht, hx⟩, -⟩ := hy
      simp only [coreStep]
      rw [← capPoint_eq_coreGerm ht.le hx.le, capPoint_capInv, ← add_smul, sub_add_cancel,
        one_smul])
    (fun s hs => by
      have hmono : StrictMono fun t => (1 - s) * (1 + t / 4) + s * axisGerm t :=
        strictMono_of_deriv_pos fun t => by
          have h : HasDerivAt (fun t => (1 - s) * (1 + t / 4) + s * axisGerm t)
              ((1 - s) * (1 / 4) + s * deriv axisGerm t) t :=
            (((hasDerivAt_id' t).div_const 4).const_add 1).const_mul (1 - s) |>.add
              ((contDiff_axisGerm.differentiable (by simp) t).hasDerivAt.const_mul s)
          rw [h.deriv]
          rcases hs.1.eq_or_lt with e | e
          · subst e; norm_num
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hs.2]) (by norm_num))
              (mul_pos e (deriv_axisGerm_pos t))
      rintro _ ⟨⟨x, t⟩, ⟨rfl, ht⟩, rfl⟩ _ ⟨⟨x', t'⟩, ⟨rfl, ht'⟩, rfl⟩ h
      rw [coreStep_axis s (by linarith [ht.1]), coreStep_axis s (by linarith [ht'.1])] at h
      rw [hmono.injective (smul_left_injective ℝ (ne_zero_of_mem_unit_sphere (skyPoint 0)) h)])
    (fun s hs => by
      rintro _ ⟨⟨x, t⟩, ⟨rfl, ht⟩, rfl⟩
      exact bijective_fderiv_coreStep hs (by linarith [ht.1]))
    (fun s hs => by
      rintro _ ⟨⟨x, t⟩, ⟨rfl, ht⟩, rfl⟩
      rcases le_or_gt t (3 / 4) with h | h
      · refine Or.inl (mem_ball_zero_iff.2 ?_)
        rw [coreStep_axis s (by linarith [ht.1]), norm_smul, norm_eq_of_mem_sphere, mul_one,
          Real.norm_eq_abs, abs_lt]
        obtain ⟨h1, h2⟩ := abs_le.1 (abs_axisGerm_le h)
        constructor <;> nlinarith [hs.1, hs.2, ht.1]
      · exact Or.inr (by simp [V, capInv_capPoint, h]))
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hO : IsOpen {w : R3 × ℝ | ∀ᶠ v in 𝓝 (capPoint w), ∀ t, Θ t v = coreStep (τ t) v} :=
    isOpen_setOfPred_eventually_nhds.preimage contDiff_capPoint.continuous
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_singleton.prod isCompact_Icc).exists_thickening_subset_open
    hO fun w hw => (eventually_nhdsSet_iff_forall.1 hev) _ (mem_image_of_mem _ hw)
  refine ⟨Θ 1, Θ' 1, min δ 1, hΘ.contDiff 1, hΘ'.contDiff 1, fun v => (hinv 1 v).1,
    fun v => (hinv 1 v).2, hΘ.det_fderiv_pos 1, fun v hv => hΘ.eq_of_notMem 1 (by simpa using hv),
    lt_min hδ one_pos, min_le_right _ _, fun w hw hx => ?_⟩
  rw [lt_min_iff] at hx
  rcases le_or_gt w.2 8 with h8 | h8
  · have hd : dist w ((0 : R3), w.2) < δ := by
      rw [Prod.dist_eq, dist_zero_right, dist_self, max_eq_left (norm_nonneg _)]
      exact hx.1
    have hmem := hδO (mem_thickening_iff.2 ⟨((0 : R3), w.2), ⟨rfl, hw, h8⟩, hd⟩)
    rw [(show ∀ t, Θ t (capPoint w) = coreStep (τ t) (capPoint w) from
      Eventually.self_of_nhds hmem) 1, hτ1, coreStep, capInv_capPoint]
    simp
  · rw [← capPoint_eq_coreGerm (by linarith) hx.2.le]
    refine hΘ.eq_of_notMem 1 fun h => ?_
    rw [mem_ball_zero_iff, capPoint, coreBack, norm_sphereWise] at h
    linarith [le_capNorm w, show capNorm w < 3 from h]

/-! ### The model -/

private theorem coreGerm_mem_cap {w : R3 × ℝ} {y : R3} (hy : ‖y‖ < 1)
    (hw : ‖spaceToBall w‖⁻¹ • spaceToBall w = (skyPoint y : E4)) :
    -2 < w.2 ∧ ‖w.1‖ ≤ 4 * ‖y‖ := by
  set r := ‖spaceToBall w‖
  have hr1 : r ≤ 1 := norm_spaceToBall_le_one w
  have hr : 0 < r := (norm_nonneg _).lt_of_ne fun e => by
    change 0 = r at e
    rw [← e, inv_zero, zero_smul] at hw
    exact ne_zero_of_mem_unit_sphere (skyPoint y) hw.symm
  set D := ‖w.1‖ ^ 2 + (1 - pressTime w.2) ^ 2
  have hD : 0 < D := ballDenom_pos w
  have e : spaceToBall w = r • (skyPoint y : E4) := by rw [← hw, smul_inv_smul₀ hr.ne']
  rw [spaceToBall_eq, skyPoint_eq_axial, smul_axial] at e
  obtain ⟨h1, h2⟩ := axial_inj e
  have hneg : ‖w.1‖ ^ 2 + pressTime w.2 ^ 2 < 1 := by
    have : ballHeight w.1 (pressTime w.2) < 0 := h2 ▸ mul_neg_of_pos_of_neg hr
      (div_neg_of_neg_of_pos (by nlinarith [norm_nonneg y]) (by positivity))
    rw [ballHeight, div_lt_iff₀ hD] at this
    linarith
  have hp : -1 ≤ pressTime w.2 := by nlinarith [sq_nonneg ‖w.1‖]
  refine ⟨neg_two_lt_of_neg_one_le_pressTime hp, ?_⟩
  have hD4 : D ≤ 4 := by nlinarith
  have h3 := congrArg norm h1
  simp only [norm_smul, Real.norm_eq_abs, ballWidth] at h3
  rw [abs_of_pos (div_pos two_pos hD), abs_of_pos (by positivity)] at h3
  have h4 : r * (2 / (‖y‖ ^ 2 + 1)) ≤ 2 := by
    have := div_le_self zero_le_two (show 1 ≤ ‖y‖ ^ 2 + 1 by nlinarith)
    nlinarith
  have h5 : 2 / 4 * ‖w.1‖ ≤ 2 / D * ‖w.1‖ :=
    mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right h4 (norm_nonneg y)]

private theorem exists_axisGerm_eq_zero :
    ∃ t, -2 < t ∧ t < -1 ∧ spaceToBall ((0 : R3), t) = 0 := by
  obtain ⟨hs, hz⟩ := ballToSpace_spec (y := 0) (by simp)
  set z := ballToSpace 0
  rw [spaceToBall_eq, ← show axial 0 0 0 = (0 : E4) by simp [axial_apply]] at hz
  obtain ⟨h1, h2⟩ := axial_inj hz
  have hx : z.1 = 0 := by
    rw [zero_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_left (div_pos two_pos (ballDenom_pos z)).ne'
  have hp : pressTime z.2 = -1 := by
    rw [hx, ballHeight, norm_zero, div_eq_zero_iff] at h2
    have := pressTime_nonpos z.2
    rcases h2 with h | h
    · nlinarith
    · nlinarith
  refine ⟨z.2, neg_two_lt_of_neg_one_le_pressTime hp.ge, ?_, ?_⟩
  · by_contra h
    linarith [neg_one_lt_pressTime (not_lt.1 h)]
  · rw [← hx]
    exact (ballToSpace_spec (y := 0) (by simp)).2

/-- **The model of the core**: a positive diffeomorphism of four-space, the inverse squeeze far
away, that takes the glued space-time to the view of the ball exactly near the centre, and in
the directions of a small cap up to a factor at least `1`, meeting all points there. -/
theorem exists_coreModel : ∃ (Ω Ωi : E4 → E4) (ρ ε : ℝ),
    ContDiff ℝ ∞ Ω ∧ ContDiff ℝ ∞ Ωi ∧ (∀ v, Ωi (Ω v) = v) ∧ (∀ v, Ω (Ωi v) = v) ∧
    (∀ v, 0 < (fderiv ℝ Ω v).det) ∧
    (∀ v, 4 ≤ ‖v‖ → Ω v = sphereWise (fun _ => (squeeze 1).symm) v) ∧
    0 < ρ ∧ ρ < 1 ∧ 0 < ε ∧
    (∀ w : R3 × ℝ, ‖spaceToBall w‖ ≤ ρ → 0 < 1 + w.2 / 4 ∧
      Ω (spaceTime.symm (glueMap 0 1 (1 / 4) w)) = spaceToBall w) ∧
    (∀ w : R3 × ℝ, ρ ≤ ‖spaceToBall w‖ → ∀ x : R3, ‖x‖ < ε →
      ‖spaceToBall w‖⁻¹ • spaceToBall w = (skyPoint x : E4) →
      0 < 1 + w.2 / 4 ∧ ρ ≤ ‖Ω (spaceTime.symm (glueMap 0 1 (1 / 4) w))‖ ∧
        ‖Ω (spaceTime.symm (glueMap 0 1 (1 / 4) w))‖⁻¹ •
          Ω (spaceTime.symm (glueMap 0 1 (1 / 4) w)) = (skyPoint x : E4)) ∧
    ∀ v : E4, ρ ≤ ‖Ω v‖ → ∀ x : R3, ‖x‖ < ε → ‖Ω v‖⁻¹ • Ω v = (skyPoint x : E4) →
      ∃ w : R3 × ℝ, spaceTime.symm (glueMap 0 1 (1 / 4) w) = v ∧ ρ ≤ ‖spaceToBall w‖ ∧
        ‖spaceToBall w‖⁻¹ • spaceToBall w = (skyPoint x : E4) := by
  obtain ⟨H, Hi, δ, hH, hHi, hl, hr, hdet, hfar, hδ, hδ1, htube⟩ := exists_coreMap
  obtain ⟨t₀, ht₀, ht₀', hz₀⟩ := exists_axisGerm_eq_zero
  -- near the centre of the ball
  have hev : ∀ᶠ y in 𝓝 (0 : E4), ‖y‖ < 1 ∧ -2 < (ballToSpace y).2 ∧ (ballToSpace y).2 < -1 ∧
      ‖(ballToSpace y).1‖ < δ := by
    have h0 : ballToSpace 0 = ((0 : R3), t₀) := by
      obtain ⟨hs, hs'⟩ := ballToSpace_spec (y := 0) (by simp)
      exact injOn_spaceToBall hs (show t₀ < 0 by linarith) (hs'.trans hz₀.symm)
    have hc := (contDiffOn_ballToSpace.contDiffAt (ball_mem_nhds 0 one_pos)).continuousAt
    have hin : {w : R3 × ℝ | -2 < w.2 ∧ w.2 < -1 ∧ ‖w.1‖ < δ} ∈ 𝓝 (ballToSpace 0) := by
      refine ((isOpen_lt continuous_const continuous_snd).inter
        ((isOpen_lt continuous_snd continuous_const).inter
          (isOpen_lt continuous_fst.norm continuous_const))).mem_nhds ?_
      rw [h0]
      exact ⟨ht₀, ht₀', by simpa using hδ⟩
    filter_upwards [hc.eventually hin,
      ball_mem_nhds (0 : E4) one_pos] with y h1 h2
    exact ⟨mem_ball_zero_iff.1 h2, h1⟩
  obtain ⟨ρ', hρ', hρball⟩ := Metric.eventually_nhds_iff.1 hev
  set ρ := min (ρ' / 2) (1 / 2)
  have hρ : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hcore : ∀ w : R3 × ℝ, ‖spaceToBall w‖ ≤ ρ → -2 < w.2 ∧ w.2 < -1 ∧ ‖w.1‖ < δ := by
    intro w hw
    obtain ⟨h1, h2⟩ := hρball (y := spaceToBall w) (by
      rw [dist_zero_right]; linarith [min_le_left (ρ' / 2) (1 / 2)])
    have hw0 : w.2 < 0 := not_le.1 fun h => h1.ne (norm_spaceToBall_eq_one h)
    obtain ⟨hs, hs'⟩ := ballToSpace_spec h1
    rwa [injOn_spaceToBall hs hw0 hs'] at h2
  have hΩ : ∀ w, -2 ≤ w.2 → ‖w.1‖ < δ →
      H (coreBack (spaceTime.symm (glueMap 0 1 (1 / 4) w))) = coreGerm w := htube
  -- the directions of a small cap
  have hU : IsOpen ((fun v => capInv (Hi v)) ⁻¹' {w : R3 × ℝ | -2 < w.2 ∧ ‖w.1‖ < δ}) :=
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_fst.norm continuous_const)).preimage
        (contDiff_capInv.continuous.comp hHi.continuous)
  have hcap : ∀ᶠ x in 𝓝 (0 : R3), ∀ r ∈ Icc ρ 4,
      r • (skyPoint x : E4) ∈ (fun v => capInv (Hi v)) ⁻¹' {w : R3 × ℝ | -2 < w.2 ∧ ‖w.1‖ < δ} := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr' => ?_
    have hsky : Continuous fun x : R3 => (skyPoint x : E4) :=
      continuous_subtype_val.comp (Knot.continuous_stereoInv.comp Knot.mirrorMap.continuous)
    refine (continuous_snd.smul (hsky.comp continuous_fst)).continuousAt.eventually
      (hU.mem_nhds ?_)
    obtain ⟨t, ⟨ht, -⟩, e⟩ := intermediate_value_Icc (show t₀ ≤ 12 by linarith)
      contDiff_axisGerm.continuous.continuousOn (show r ∈ Icc (axisGerm t₀) (axisGerm 12) by
        have h1 : axisGerm t₀ = 0 := by
          have h := coreGerm_axis t₀
          rw [coreGerm, hz₀, smul_zero] at h
          exact (smul_eq_zero.1 h.symm).resolve_right (ne_zero_of_mem_unit_sphere _)
        have h2 : axisGerm 12 = 4 := by
          rw [axisGerm, coreRise_of_ge (by norm_num), pressTime_of_nonneg (by norm_num)]
          norm_num
        rw [h1, h2]
        exact ⟨by linarith [hr'.1], hr'.2⟩)
    show capInv (Hi (r • (skyPoint 0 : E4))) ∈ {w : R3 × ℝ | -2 < w.2 ∧ ‖w.1‖ < δ}
    rw [← e, ← coreGerm_axis, ← hΩ (0, t) (by simp; linarith) (by simpa using hδ)]
    rw [hl, show coreBack _ = capPoint (0, t) from rfl, capInv_capPoint]
    exact ⟨by simp; linarith, by simpa using hδ⟩
  obtain ⟨ε', hε', hεcap⟩ := Metric.eventually_nhds_iff.1 hcap
  set ε := min ε' (δ / 5)
  have hε : 0 < ε := lt_min hε' (by linarith)
  refine ⟨fun v => H (coreBack v), fun v => coreFore (Hi v), ρ, ε,
    hH.comp contDiff_coreBack, contDiff_coreFore.comp hHi,
    fun v => by simp only [hl, coreFore_coreBack], fun v => by simp only [coreBack_coreFore, hr],
    fun v => ?_, fun v hv => ?_, hρ, (min_le_right _ _).trans_lt (by norm_num), hε,
    fun w hw => ?_, fun w hw x hx hdir => ?_, fun v hv x hx hdir => ?_⟩
  · rw [show (fun v => H (coreBack v)) = H ∘ coreBack from rfl,
      fderiv_comp v (hH.differentiable (by simp) _) (contDiff_coreBack.differentiable (by simp) _)]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hdet _) (det_fderiv_coreBack_pos v)
  · have hn : ‖coreBack v‖ = ‖v‖ := norm_sphereWise _ _
    dsimp only
    rw [hfar _ (by linarith), coreBack_of_le hv]
  · obtain ⟨h1, h2, h3⟩ := hcore w hw
    dsimp only
    rw [hΩ w h1.le h3, coreGerm, coreFactor_of_le h2.le, one_smul]
    exact ⟨by linarith, rfl⟩
  · have hx1 : ‖x‖ < 1 := by linarith [min_le_right ε' (δ / 5)]
    obtain ⟨h1, h2⟩ := coreGerm_mem_cap hx1 hdir
    have hm := one_le_coreFactor w
    have hpos : 0 < ‖spaceToBall w‖ := hρ.trans_le hw
    dsimp only
    rw [hΩ w h1.le (by linarith [min_le_right ε' (δ / 5)]), coreGerm]
    refine ⟨by linarith, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
      nlinarith
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), ← hdir, smul_smul]
      congr 1
      field_simp
  · have hv' : ρ ≤ ‖H (coreBack v)‖ := hv
    set r := ‖H (coreBack v)‖
    have hrv : H (coreBack v) = r • (skyPoint x : E4) := by
      rw [← hdir, smul_inv_smul₀ (hρ.trans_le hv').ne']
    have hx1 : ‖x‖ < 1 := by linarith [min_le_right ε' (δ / 5)]
    obtain ⟨w, hw2, hwx, hgw⟩ : ∃ w, -2 ≤ w.2 ∧ ‖w.1‖ < δ ∧
        coreGerm w = r • (skyPoint x : E4) := by
      rcases le_or_gt r 4 with h4 | h4
      · obtain ⟨h1, h2⟩ := hεcap (y := x)
          (by rw [dist_zero_right]; exact hx.trans_le (min_le_left _ _)) r ⟨hv', h4⟩
        refine ⟨_, h1.le, h2, ?_⟩
        rw [← hΩ _ h1.le h2]
        show H (capPoint (capInv _)) = _
        rw [capPoint_capInv, hr]
      · set q := √(1 + ‖x‖ ^ 2)
        have hq : 0 < q := Real.sqrt_pos.2 (by positivity)
        have hq2 : q ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [norm_nonneg x]⟩
        have hrq : 2 ≤ r / q := (le_div_iff₀ hq).2 (by linarith)
        refine ⟨(x, 4 * (r / q - 1)), by simp; linarith, by linarith [min_le_right ε' (δ / 5)], ?_⟩
        rw [coreGerm, spaceToBall_of_nonneg (by simp; linarith), coreFactor,
          coreRise_of_ge (by simp; linarith), smoothTransition.one_of_one_le (by simp; linarith),
          one_mul, show (1 + 4 * (r / q - 1) / 4) * q = r by field_simp; ring]
        rfl
    have hv0 : spaceTime.symm (glueMap 0 1 (1 / 4) w) = v := by
      have h := congrArg (fun u => coreFore (Hi u)) ((hΩ w hw2 hwx).trans (hgw.trans hrv.symm))
      simpa [hl, coreFore_coreBack] using h
    have hρw : ρ ≤ ‖spaceToBall w‖ := by
      by_contra hlt
      obtain ⟨-, h2, -⟩ := hcore w (le_of_not_ge hlt)
      rw [coreGerm, coreFactor_of_le h2.le, one_smul] at hgw
      have := congrArg norm hgw
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
        abs_of_pos (hρ.trans_le hv')] at this
      linarith
    refine ⟨w, hv0, hρw, ?_⟩
    have hm : 0 < coreFactor w := lt_of_lt_of_le one_pos (one_le_coreFactor w)
    have hn : coreFactor w * ‖spaceToBall w‖ = r := by
      have := congrArg norm hgw
      rw [coreGerm, norm_smul, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hm, abs_of_pos (hρ.trans_le hv')] at this
      exact this
    have hns : 0 < ‖spaceToBall w‖ := hρ.trans_le hρw
    refine smul_right_injective E4 (hρ.trans_le hv').ne' ?_
    show r • (‖spaceToBall w‖⁻¹ • spaceToBall w) = r • (skyPoint x : E4)
    rw [smul_smul, ← hgw, coreGerm, ← hn, mul_assoc, mul_inv_cancel₀ hns.ne', mul_one]

end Lasagna.GlTwo

end
