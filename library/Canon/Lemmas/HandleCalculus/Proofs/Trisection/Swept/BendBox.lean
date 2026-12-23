/-
The box of the sweep of a bend.
-/
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.BendTube
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.BendChart

/-!
# The box of a bend

In a chart of four-space over the slab in which a function is a multiple of the sweep of a bend
and the height of the model that multiple of the depth, the narrow box in the coordinates of the
disc is a box of a sweep; where it meets the boundary the function is negative.  At the top the
sweep rises into the half-space where it is negative and out of it where it is positive.

## Main results

* `HandleCalculus.Trisect.isSweepBox_bend`: the box;
* `HandleCalculus.Trisect.discInv_zero`: its centre is the critical point of the sweep;
* `HandleCalculus.Trisect.bendSweep_neg_of_share_eq`: negative on the boundary;
* `HandleCalculus.Trisect.exists_rise_bendSweep`: the rise at the top.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

open PieceSplitting Canon.BirthModel

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- At the top the sweep rises downwards where it is negative and upwards where it is
positive. -/
theorem exists_rise_bendSweep {x : Space} {s : ℝ}
    (hs : height 1 (-1) 0 x * s < 0 ∨ s = 0 ∧ height 1 (-1) 0 x = 0) :
    ∃ u : Space, 0 < fderiv ℝ bendSweep (x, 0) (u, s) := by
  set B := fderiv ℝ bendSweep (x, 0)
  have hB : ∀ u : Space, B (u, 0) = fderiv ℝ (height 1 (-1) 0) x u := fun u => by
    have h := (contDiff_bendSweep.differentiable (by simp) (x, (0 : ℝ))).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : ℝ))
    rw [show bendSweep ∘ (fun p : Space => (p, (0 : ℝ))) = height 1 (-1) 0 from
      funext bendSweep_zero] at h
    rw [h.fderiv]
    rfl
  have haxis : ∀ u : ℝ, u ^ 2 = 1 → x = axisPoint u → 0 < B (0, s) := by
    rintro u hu rfl
    have hn : ‖axisPoint u‖ ^ 2 ≤ 1024 := by
      simp [axisPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hu]
    rw [height_top hn] at hs
    replace hs : (u ^ 3 / 3 - u) * s < 0 := by
      rcases hs with h | ⟨-, h⟩
      · simpa [axisPoint] using h
      · simp [axisPoint] at h
        have hu0 : u = 0 := by
          linear_combination (-3 / 2 : ℝ) * h + (1 / 2 : ℝ) * u * hu
        simp [hu0] at hu
    have e : ((0 : Space), s) = s • ((0 : Space), (1 : ℝ)) := by simp
    rw [e, map_smul, smul_eq_mul, fderiv_bendSweep_depth_axisPoint hu]
    have := deriv_sweepWeight_neg (zero_lt_one' ℝ)
    have : u ^ 3 = u := by rw [pow_succ, hu, one_mul]
    nlinarith
  by_cases hx : x = axisPoint 1
  · exact ⟨0, haxis 1 (one_pow 2) hx⟩
  by_cases hx' : x = axisPoint (-1)
  · exact ⟨0, haxis (-1) (by norm_num) hx'⟩
  have hA : 0 < B (field 1 (-1) x, 0) := by
    rw [hB]
    exact fderiv_height_field_pos (one_pow 2) (by norm_num) (left_mem_Icc.2 zero_le_one) hx hx'
  set A := B (field 1 (-1) x, 0)
  refine ⟨((|B (0, s)| + 1) / A) • field 1 (-1) x, ?_⟩
  have e : ((((|B (0, s)| + 1) / A) • field 1 (-1) x, s) : Space × ℝ) =
      ((|B (0, s)| + 1) / A) • (field 1 (-1) x, (0 : ℝ)) + (0, s) := by simp
  rw [e, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hA.ne']
  linarith [neg_abs_le (B (0, s))]

/-- The centre of the box is the critical point of the sweep. -/
theorem discInv_zero {z₀ : ℝ} (hz : z₀ < 1) (hw : sweepWeight z₀ = 1 / 2) :
    discInv (0 : ℂ × ℂ) = ((0 : Space), z₀) := by
  have h : ((0 : Space), z₀) ∈ discDomain := ⟨by simp, by simp, hz⟩
  rw [show (0 : ℂ × ℂ) = discCoord ((0 : Space), z₀) from ?_]
  · exact injOn_discCoord.leftInvOn_invFunOn h
  have hs : discSide (0 : Space) = 0 := by simp [discSide]
  simp [discCoord, discLift, discShift, hs, hw]
  rfl

/-- Where the window meets the top the sweep is negative. -/
theorem bendSweep_neg_of_share_eq {δ : ℝ} (hδ' : δ ≤ 1 / 400) {r : ℂ × ℂ}
    (hr : r ∈ discWindow (3 * δ / 10)) (h : discShare r = -1) :
    bendSweep (discInv r) < 0 := by
  have ha : 3 * δ / 10 ≤ 1 / 1000 := by linarith
  obtain ⟨hd, hc, -⟩ := discInv_spec ha hr
  rw [bendSweep_eq hd, hc, sub_neg]
  refine pow_lt_pow_left₀ ?_ (norm_nonneg _) two_ne_zero
  by_contra! hle
  have h1 : ‖r.1‖ ≤ 1 / 1000 := hle.trans (hr.1.le.trans ha)
  have hre := abs_le.1 ((Complex.abs_re_le_norm r.1).trans h1)
  have him := abs_le.1 ((Complex.abs_im_le_norm r.1).trans h1)
  obtain ⟨hu, hX, hXr⟩ := bounds_of_window ha hr.1.le hr.2.1.le
  rw [discShare_eq] at h
  rw [abs_le] at hu hX hXr
  have hsq : √(3 / 2 : ℝ) ≤ 5 / 4 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hx : |√(3 / 2) * r.1.re| ≤ 1 / 500 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [abs_le.2 hre, Real.sqrt_nonneg (3 / 2 : ℝ), abs_nonneg r.1.re]
  rw [abs_le] at hx
  have hq : 2 * r.1.im ^ 2 / (6 + discFirst r) ≤ 1 / 100 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  simp only [discShift] at h
  nlinarith

variable {k : ℕ}

/-- **The box of a bend.** -/
theorem isSweepBox_bend {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 400) (hε : 0 < ε)
    {Λ : OpenPartialHomeomorph (Space × ℝ) E4} (hΛs : Λ.source = bendSlab)
    (hΛc : ContDiffOn ℝ ∞ Λ Λ.source) (hΛc' : ContDiffOn ℝ ∞ Λ.symm Λ.target)
    (hheight : ∀ r ∈ bendSlab, Model.height k (Λ r) = -(ε * r.2)) {h : E4 → ℝ}
    (hh : ∀ r ∈ bendSlab, -1 / 4 < r.2 → h (Λ r) = ε * bendSweep r)
    {W : Set (ℂ × ℂ)} (hW : IsOpen W) (hKW : boxRegion δ ⊆ W) (hWw : W ⊆ boxWindow δ) :
    IsSweepBox k h (fun q => Λ (discInv (boxScale δ q))) W (boxRegion δ) := by
  have ha : 3 * δ / 10 ≤ 1 / 1000 := by linarith
  obtain ⟨hKc, -, -, hbox, hclosed⟩ := boxRegion_spec hδ hδ'
  -- the window goes into the slab
  have hwin : ∀ q ∈ W, discInv (boxScale δ q) ∈ bendSlab ∧
      -1 / 4 < (discInv (boxScale δ q)).2 := fun q hq => by
    obtain ⟨hd, -, -, hz, -⟩ := discInv_spec ha (hWw hq)
    exact ⟨⟨mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 (by norm_num) (hd.1.trans (by norm_num))),
      by linarith, by linarith [hd.2.2]⟩, hz⟩
  have hdepth : ∀ q ∈ W, (Model.height k (Λ (discInv (boxScale δ q))) < 0 ↔
      -1 < discShare (boxScale δ q)) ∧
      (Model.height k (Λ (discInv (boxScale δ q))) = 0 ↔ discShare (boxScale δ q) = -1) :=
    fun q hq => by
      obtain ⟨-, -, -, -, -, -, h0, hpos⟩ := discInv_spec ha (hWw hq)
      rw [hheight _ (hwin q hq).1, neg_neg_iff_pos, neg_eq_zero, mul_eq_zero]
      exact ⟨(mul_pos_iff_of_pos_left hε).trans hpos, (or_iff_right hε.ne').trans h0⟩
  set back : E4 → ℂ × ℂ := fun y =>
    ((10 : ℝ) • (discCoord (Λ.symm y)).1, (10 / δ) • (discCoord (Λ.symm y)).2)
  have hback : ∀ q ∈ W, back (Λ (discInv (boxScale δ q))) = q := fun q hq => by
    simp only [back]
    rw [Λ.left_inv (hΛs ▸ (hwin q hq).1), (discInv_spec ha (hWw hq)).2.1]
    simp only [boxScale, smul_smul]
    rw [show (10 : ℝ) * (1 / 10) = 1 by norm_num, show 10 / δ * (δ / 10) = 1 by field_simp,
      one_smul, one_smul]
  have hsmooth : ∀ q ∈ W, ContDiffAt ℝ ∞ (fun q => Λ (discInv (boxScale δ q))) q := fun q hq =>
    (hΛc.contDiffAt (Λ.open_source.mem_nhds (hΛs ▸ (hwin q hq).1))).comp q
      ((contDiffAt_discInv ha (hWw hq)).comp q (contDiff_boxScale δ).contDiffAt)
  refine ⟨hW, ?_, fun q hq => ?_, ⟨ε / 100, ε * δ ^ 2 / 100, by positivity, by positivity,
    div_le_div_of_nonneg_right (mul_le_of_le_one_right hε.le (by nlinarith)) (by norm_num),
    fun q hq => ?_⟩, hKc, hKW, hbox, fun q h1 h2 => ?_, fun q h1 h2 => ?_, fun q hq h0 => ?_⟩
  · exact fun a ha' b hb e => by rw [← hback a ha', ← hback b hb]; exact congrArg back e
  · refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hW.mem_nhds hq) fun y hy => (hsmooth y hy).contMDiffAt) ?_
    rw [mfderiv_eq_fderiv]
    have hd := ((hsmooth q hq).differentiableAt (by simp)).hasFDerivAt
    have hsym := hΛc'.contDiffAt (Λ.open_target.mem_nhds
      (Λ.map_source (hΛs ▸ (hwin q hq).1)))
    have hco : ContDiffAt ℝ ∞ discCoord (Λ.symm (Λ (discInv (boxScale δ q)))) := by
      rw [Λ.left_inv (hΛs ▸ (hwin q hq).1)]
      exact contDiffOn_discCoord.contDiffAt
        (isOpen_discDomain.mem_nhds (discInv_spec ha (hWw hq)).1)
    have hb : ContDiffAt ℝ ∞ back (Λ (discInv (boxScale δ q))) :=
      ((hco.comp _ hsym).fst.const_smul (10 : ℝ)).prodMk
        ((hco.comp _ hsym).snd.const_smul (10 / δ))
    have hid := ((hb.differentiableAt (by simp)).hasFDerivAt.comp q hd).unique
      ((hasFDerivAt_id q).congr_of_eventuallyEq
        (eventually_of_mem (hW.mem_nhds hq) fun y hy => by exact hback y hy))
    have hinj : Injective (fderiv ℝ (fun q => Λ (discInv (boxScale δ q))) q) := fun u v e => by
      have hu := DFunLike.congr_fun hid u
      have hv := DFunLike.congr_fun hid v
      simp only [ContinuousLinearMap.comp_apply, e] at hu hv
      exact hu.symm.trans hv
    have hfr : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ E4 := by
      simp [Complex.finrank_real_complex]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr
      (f := (fderiv ℝ (fun q => Λ (discInv (boxScale δ q))) q).toLinearMap)).1 hinj⟩
  · obtain ⟨hd, hc, -⟩ := discInv_spec ha (hWw hq)
    rw [hh _ (hwin q hq).1 (hwin q hq).2, bendSweep_eq hd, hc]
    simp only [boxScale, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  · obtain ⟨hK, hs⟩ := hclosed q h1 h2
    exact (hdepth q (hKW hK)).1.2 hs
  · have e1 : ‖(boxScale δ q).1‖ = 1 / 10 := by simp [boxScale, h1]
    have e2 : ‖(boxScale δ q).2‖ ≤ δ / 10 := by
      simp only [boxScale, norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < δ / 10 by positivity)]
      exact mul_le_of_le_one_right (by positivity) h2.le
    obtain ⟨τ, hτ, hτe, hin, hafter⟩ := exists_share_eq (show δ / 10 ≤ 1 / 1000 by linarith) e1 e2
    have hK : ∀ t ∈ Icc τ 0, boxFlow t q ∈ boxRegion δ := fun t ht => by
      obtain ⟨b1, b2, b3, b4⟩ := hin t ht
      show ‖(boxScale δ (boxFlow t q)).2‖ ≤ δ / 5 ∧ _
      rw [boxScale_boxFlow]
      refine ⟨b1.trans (by linarith), b2, b3, ?_, b4.trans (by norm_num)⟩
      rcases ht.1.eq_or_lt with rfl | h
      · exact hτe.ge
      · exact (hafter t ⟨h, ht.2⟩).le
    refine ⟨τ, hτ.le, hK, fun t ht => (hdepth _ (hKW (hK t (Ioc_subset_Icc_self ht)))).1.2 ?_,
      (hdepth _ (hKW (hK τ (left_mem_Icc.2 hτ.le)))).2.2 ?_⟩
    · rw [boxScale_boxFlow]; exact hafter t ht
    · rw [boxScale_boxFlow]; exact hτe
  · -- the depth rises through the top
    have hs := (hdepth q hq).2.1 h0
    obtain ⟨h2, hx, hy, -⟩ := hWw hq
    have e0 : boxFlow 0 (boxScale δ q) = boxScale δ q := by simp
    obtain ⟨d, hd, hdpos⟩ := exists_hasDerivAt_share ha 0 (r := boxScale δ q)
      (by rw [e0]; exact h2.le) (by rw [e0]; exact hx.le) (by rw [e0]; exact hy.le)
    have hd0 : 0 < d := hdpos (by rw [e0, hs]; norm_num)
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), boxFlow t q ∈ W := by
      have hc : ContinuousAt (fun t => boxFlow t q) (0 : ℝ) := by
        simp only [boxFlow_apply]; fun_prop
      refine hc.eventually_mem ?_
      rw [show boxFlow (0 : ℝ) q = q by simp]
      exact hW.mem_nhds hq
    have hz : DifferentiableAt ℝ (fun t => (discInv (boxScale δ (boxFlow t q))).2) (0 : ℝ) := by
      have h1 : ContDiffAt ℝ ∞ discInv (boxScale δ (boxFlow (0 : ℝ) q)) := by
        rw [show boxFlow (0 : ℝ) q = q by simp]
        exact contDiffAt_discInv ha (hWw hq)
      refine ((h1.differentiableAt (by simp)).comp (0 : ℝ) ?_).snd
      simp only [boxScale, boxFlow_apply]
      fun_prop
    set z := fun t => (discInv (boxScale δ (boxFlow t q))).2
    obtain ⟨hd', -, -, -, -, -, hz0, -⟩ := discInv_spec ha (hWw hq)
    have hzero : z 0 = 0 := by simpa [z] using hz0.2 hs
    have hw : HasDerivAt (fun t => sweepWeight (z t)) (deriv sweepWeight 0 * deriv z 0) 0 := by
      have := (contDiff_sweepWeight.differentiable (by simp) (z 0)).hasDerivAt.comp 0 hz.hasDerivAt
      rwa [hzero] at this
    have heq : d = -2 * (deriv sweepWeight 0 * deriv z 0) := by
      refine hd.unique (((hw.const_mul 2).const_sub 1).congr_of_eventuallyEq ?_ |>.congr_deriv ?_)
      · filter_upwards [hnear] with t ht
        obtain ⟨-, hc, -⟩ := discInv_spec ha (hWw ht)
        rw [← boxScale_boxFlow, ← hc, discShare_discCoord]
      · ring
    have hz' : 0 < deriv z 0 := by
      by_contra! hle
      nlinarith [deriv_sweepWeight_neg (zero_lt_one' ℝ)]
    refine ⟨-(ε * deriv z 0), by nlinarith, ?_⟩
    refine (hz.hasDerivAt.const_mul ε).neg.congr_of_eventuallyEq ?_
    filter_upwards [hnear] with t ht
    exact hheight _ (hwin _ ht).1

end HandleCalculus.Trisect

end
