/-
A map of the plane without two points which exchanges two of its ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoleRoots
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlaneMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Plane

/-!
# A map of the plane without two points

The plane without the points zero and one has three ends.  There is an embedding of it in itself
which is `1 - w` near the point zero and `-w` near infinity, and which takes a neighbourhood of the
point one to the outside of a small disc around zero.

## Main results

* `FurtherProofs.PropertyP.exists_pantsPlane`
-/

open scoped ContDiff ComplexConjugate Topology
open Set Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- A step from one to zero with small slope. -/
private theorem exists_slowStep : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ LipschitzWith (1 / 2) χ ∧
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ≤ 2, χ t = 1) ∧ ∀ t, 6 ≤ t → χ t = 0 := by
  let χ : ℝ → ℝ := fun t => 1 - (lateTime (t - 2) - lateTime (t - 4)) / 2
  have h1 : ∀ t, HasDerivAt χ (-((Real.smoothTransition ((t - 2) / 2) -
      Real.smoothTransition ((t - 4) / 2)) / 2)) t := fun t =>
    ((((hasDerivAt_lateTime (t - 2)).comp_sub_const t 2).sub
      ((hasDerivAt_lateTime (t - 4)).comp_sub_const t 4)).div_const 2).const_sub 1
  have h2 : ∀ t, 0 ≤ Real.smoothTransition ((t - 2) / 2) - Real.smoothTransition ((t - 4) / 2) :=
    fun t => sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))
  have h3 : Antitone χ := antitone_of_hasDerivAt_nonpos h1 fun t =>
    neg_nonpos.2 (div_nonneg (h2 t) two_pos.le)
  have h4 : ∀ t ≤ 2, χ t = 1 := fun t ht => by
    simp only [χ]
    rw [lateTime_of_nonpos (by linarith), lateTime_of_nonpos (by linarith)]
    norm_num
  have h5 : ∀ t, 6 ≤ t → χ t = 0 := fun t ht => by
    simp only [χ]
    rw [lateTime_of_ge (by linarith), lateTime_of_ge (by linarith)]
    ring
  refine ⟨χ, ?_, lipschitzWith_of_nnnorm_deriv_le (fun t => (h1 t).differentiableAt) fun t => ?_,
    fun t => ⟨?_, ?_⟩, h4, h5⟩
  · exact contDiff_const.sub (((contDiff_lateTime.comp (contDiff_id.sub contDiff_const)).sub
      (contDiff_lateTime.comp (contDiff_id.sub contDiff_const))).div_const 2)
  · rw [(h1 t).deriv, ← NNReal.coe_le_coe, coe_nnnorm, norm_neg, Real.norm_of_nonneg
      (div_nonneg (h2 t) two_pos.le)]
    have h6 := Real.smoothTransition.le_one ((t - 2) / 2)
    have h7 := Real.smoothTransition.nonneg ((t - 4) / 2)
    push_cast
    linarith
  · rw [← h5 _ (le_max_right t 6)]
    exact h3 (le_max_left _ _)
  · rw [← h4 _ (min_le_right t 2)]
    exact h3 (min_le_left _ _)

/-- The time of points which are far from the ends. -/
theorem pantsTime_lt {z : ℂ} (hz : z ∈ pants) {t : ℝ} (ht : 0 < t)
    (h : ∀ k, Real.exp (-(2 * Real.pi * (t + 2))) / 4 < ‖pantsMap k z‖) : pantsTime z < t := by
  by_contra! h1
  obtain ⟨k, x, h2⟩ := exists_pantsMap_eq hz (ht.trans_le h1)
  refine (h k).not_ge ?_
  have h3 := Real.pi_pos
  rw [← h2, pantsMap_pantsMap, norm_endPoint]
  gcongr

/-- **There is an embedding of the plane without two points in itself** which takes the end at zero
to the end at one and the end at infinity to itself.  It misses only a small disc, and the points
between these ends have small time afterwards. -/
theorem exists_pantsPlane : ∃ φ c : ℂ → ℂ, MapsTo φ pants pants ∧ InjOn φ pants ∧
    ContDiffOn ℝ ∞ φ pants ∧ ContDiffOn ℝ ∞ c pants ∧
    (∀ w ∈ pants, c w ≠ 0 ∧ 0 < (planeDeriv φ w).det ∧
      0 ≤ (planeDeriv φ w * complexMatrix (conj (c w * c w))).trace) ∧
    IsSquareTimes pants (fun w => 1 - w) φ ∧ IsSquareTimes pants (fun w => w) (fun w => 1 - φ w) ∧
    (∀ w, ‖w‖ ≤ 1 / 2 → φ w = 1 - w) ∧ (∀ w, 6 ≤ ‖w‖ → φ w = -w) ∧
    (∀ w ∈ pants, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 6 → pantsTime (φ w) < 1) ∧
    ∀ z ∈ pants, Real.exp (-(6 * Real.pi)) ≤ ‖z‖ → z ∈ φ '' pants := by
  obtain ⟨χ, hχ, hχl, hχ1, hχ2, hχ6⟩ := exists_slowStep
  obtain ⟨μ, hμe⟩ : ∃ μ, μ = Real.exp (-(2 * Real.pi * (1 + 2))) / 4 := ⟨_, rfl⟩
  have hμ : 0 < μ := by rw [hμe]; positivity
  have hμ6 : 4 * μ = Real.exp (-(6 * Real.pi)) := by
    rw [hμe, mul_div_cancel₀ _ four_ne_zero]
    ring_nf
  have hμ' : 4 * μ ≤ 1 / 13 := by
    rw [hμ6, Real.exp_neg, ← one_div]
    have h1 := Real.add_one_le_exp (6 * Real.pi)
    have h2 := Real.two_le_pi
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨p, hp, hpi, hpR, hpR'⟩ := exists_push hμ le_rfl
  let ψ : ℂ → ℂ := fun w => χ ‖w‖ - w
  have hχn : ∀ t, ‖(χ t : ℂ)‖ ≤ 1 := fun t => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hχ1 t).1]
    exact (hχ1 t).2
  have hχn' : ∀ t, ‖1 - (χ t : ℂ)‖ ≤ 1 := fun t => by
    have := hχ1 t
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg] <;>
      linarith [this.1, this.2]
  have hψ2 : ∀ w, ‖w‖ ≤ 2 → ψ w = 1 - w := fun w hw => by
    simp only [ψ, hχ2 _ hw, Complex.ofReal_one]
  -- far from the point one nothing is pushed
  have hfar : ∀ w : ℂ, 3 / 2 < ‖w‖ → p (ψ w) = ψ w := fun w hw => hpR _ <| by
    have h1 := norm_sub_norm_le w (χ ‖w‖)
    rw [norm_sub_rev] at h1
    linarith [hχn ‖w‖]
  have hψ0 : ∀ w ∈ pants, ψ w ≠ 0 := fun w hw h => (mem_pants.1 hw).2 <| by
    have h1 : w = χ ‖w‖ := (sub_eq_zero.1 h).symm
    have h2 : ‖w‖ ≤ 1 := by rw [h1]; exact hχn _
    rw [h1, hχ2 _ (by linarith), Complex.ofReal_one]
  have hφ : ∀ w ∈ pants, ‖1 - p (ψ w) - w‖ ≤ ‖w‖ / 2 := fun w hw => by
    rcases le_or_gt ‖w‖ 2 with h | h
    · rw [hψ2 w h]
      rcases le_or_gt (4 * μ) ‖1 - w‖ with h1 | h1
      · rw [hpR _ h1, sub_sub_cancel, sub_self, norm_zero]
        positivity
      · have h2 := hpR' _ h1
        have h3 := norm_sub_le (1 - w) (p (1 - w))
        have h4 := norm_sub_norm_le 1 w
        rw [norm_one] at h4
        rw [sub_right_comm]
        linarith
    · rw [hfar w (by linarith), sub_sub, sub_add_cancel]
      linarith [hχn' ‖w‖]
  have hφ0 : ∀ w ∈ pants, p (ψ w) ∈ pants := fun w hw => mem_pants.2
    ⟨norm_pos_iff.1 (hμ.trans (hp _ (hψ0 w hw)).2.1), fun h => by
      have h1 := hφ w hw
      have h2 := norm_pos_iff.2 (mem_pants.1 hw).1
      rw [h, sub_self, zero_sub, norm_neg] at h1
      linarith⟩
  have hlip : LipschitzWith (1 / 2 * 1) fun w : ℂ => χ ‖w‖ := hχl.comp lipschitzWith_one_norm
  have hψi : Injective ψ := fun w w' h => by
    have h1 := hlip.dist_le_mul w w'
    have h2 : w - w' = (χ ‖w‖ - χ ‖w'‖ : ℝ) := by
      push_cast
      linear_combination -h
    rw [Real.dist_eq, ← Real.norm_eq_abs, ← Complex.norm_real, ← h2, dist_eq_norm] at h1
    push_cast at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  have hlocal : ∀ w ∈ pants, ContDiffAt ℝ ∞ (fun w => p (ψ w)) w ∧
      0 < (planeDeriv (fun w => p (ψ w)) w).det ∧ (planeDeriv (fun w => p (ψ w)) w).trace ≤ 0 :=
    fun w hw => by
    rcases lt_or_ge ‖w‖ 2 with h | h
    · have h1 : (fun w => p (ψ w)) =ᶠ[𝓝 w] fun w => p (1 - w) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with v hv
        rw [hψ2 v (le_of_lt hv)]
      obtain ⟨h2, -, -, h3, h4⟩ := hp _ (hψ0 w hw)
      rw [hψ2 w h.le] at h2 h3 h4
      have h5 : HasFDerivAt (fun w => p (1 - w)) _ w :=
        (h2.differentiableAt (by simp)).hasFDerivAt.comp w ((hasFDerivAt_id w).const_sub 1)
      have h6 : planeDeriv (fun w => p (ψ w)) w = -planeDeriv p (1 - w) := by
        rw [planeDeriv, h1.fderiv_eq, h5.fderiv, planeDeriv]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [h6, Matrix.det_neg, Matrix.trace_neg]
      exact ⟨(h2.comp w (contDiffAt_const.sub contDiffAt_id)).congr_of_eventuallyEq h1, by simpa,
        neg_nonpos.2 h4⟩
    · have h1 : (fun w => p (ψ w)) =ᶠ[𝓝 w] ψ := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show 3 / 2 < ‖w‖ by linarith)] with v hv using hfar v hv
      have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => χ ‖w‖) w :=
        hχ.contDiffAt.comp w (contDiffAt_norm ℝ (mem_pants.1 hw).1)
      have h3 := (h2.differentiableAt (by simp)).hasFDerivAt
      have h4 : planeDeriv (fun w => p (ψ w)) w = !![fderiv ℝ (fun w : ℂ => χ ‖w‖) w 1 - 1, 0;
          fderiv ℝ (fun w : ℂ => χ ‖w‖) w Complex.I, -1] := by
        have h5 : ψ = fun w => ⟨χ ‖w‖ - w.re, -w.im⟩ := funext fun w => Complex.ext (by simp [ψ])
          (by simp [ψ])
        rw [planeDeriv, h1.fderiv_eq, ← planeDeriv, h5]
        refine (planeDeriv_eq (h3.sub Complex.reCLM.hasFDerivAt)
          Complex.imCLM.hasFDerivAt.neg).trans ?_
        simp
      have h5 : |fderiv ℝ (fun w : ℂ => χ ‖w‖) w 1| ≤ 1 / 2 := by
        have h6 := (fderiv ℝ (fun w : ℂ => χ ‖w‖) w).le_of_opNorm_le
          (norm_fderiv_le_of_lipschitz ℝ hlip) 1
        simpa using h6
      have h6 := abs_le.1 h5
      rw [h4, Matrix.det_fin_two_of, Matrix.trace_fin_two_of]
      refine ⟨ContDiffAt.congr_of_eventuallyEq ?_ h1, by linarith, by linarith⟩
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp w h2).sub contDiffAt_id
  have hcont : ContinuousOn (fun w => p (ψ w)) pants := fun w hw =>
    (hlocal w hw).1.continuousAt.continuousWithinAt
  refine ⟨fun w => p (ψ w), fun _ => Complex.I, hφ0,
    fun w hw w' hw' h => hψi (hpi (hψ0 w hw) (hψ0 w' hw') h),
    fun w hw => (hlocal w hw).1.contDiffWithinAt, contDiffOn_const,
    fun w hw => ⟨Complex.I_ne_zero, (hlocal w hw).2.1, ?_⟩,
    .of_slitPlane (by fun_prop) hcont fun w hw => ?_,
    .of_slitPlane (by fun_prop) (continuousOn_const.sub hcont) fun w hw => ?_,
    fun w hw => ?_, fun w hw => ?_, fun w hw h h' => pantsTime_lt (hφ0 w hw) one_pos fun k => ?_,
    fun z hz h => ?_⟩
  · have h1 : complexMatrix (conj (Complex.I * Complex.I)) = -1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [complexMatrix]
    rw [h1, mul_neg, mul_one, Matrix.trace_neg]
    exact neg_nonneg.2 (hlocal w hw).2.2
  · have h1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (mem_pants.1 hw).2.symm
    rcases le_or_gt ‖w‖ 2 with h | h
    · obtain ⟨c, hc, h2⟩ := (hp _ (hψ0 w hw)).2.2.1
      rw [h2, hψ2 w h, Complex.real_smul, mul_div_cancel_right₀ _ h1]
      exact Complex.ofReal_mem_slitPlane.2 hc
    · rw [hfar w (by linarith)]
      have h2 : ψ w / (1 - w) = 1 + -((1 - χ ‖w‖) / (1 - w)) := by
        simp only [ψ]
        field_simp
        ring
      rw [h2]
      refine Complex.mem_slitPlane_of_norm_lt_one ?_
      have h3 := norm_sub_norm_le w 1
      rw [norm_one, norm_sub_rev] at h3
      rw [norm_neg, norm_div, div_lt_one (norm_pos_iff.2 h1)]
      linarith [hχn' ‖w‖]
  · have h1 := norm_pos_iff.2 (mem_pants.1 hw).1
    have h2 : (1 - p (ψ w)) / w = 1 + (1 - p (ψ w) - w) / w := by
      have := (mem_pants.1 hw).1
      field_simp
      ring
    rw [h2]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, div_lt_one h1]
    linarith [hφ w hw]
  · show p (ψ w) = 1 - w
    rw [hψ2 w (by linarith)]
    have h1 := norm_sub_norm_le 1 w
    rw [norm_one] at h1
    exact hpR _ (by linarith)
  · show p (ψ w) = -w
    rw [hfar w (by linarith)]
    simp [ψ, hχ6 _ hw]
  · rw [← hμe]
    have h1 := hφ w hw
    have h2 := (hp _ (hψ0 w hw)).2.1
    fin_cases k
    · exact h2
    · show μ < ‖1 - p (ψ w)‖
      have h3 := norm_sub_norm_le w (w - (1 - p (ψ w)))
      rw [sub_sub_cancel, norm_sub_rev w] at h3
      linarith
    · show μ < ‖(p (ψ w))⁻¹‖
      have h3 := norm_sub_le (1 - w) (1 - p (ψ w) - w)
      have h4 := norm_sub_le 1 w
      have h5 : 1 - w - (1 - p (ψ w) - w) = p (ψ w) := by ring
      rw [h5] at h3
      rw [norm_one] at h4
      rw [norm_inv]
      exact (show μ < 10⁻¹ by linarith).trans_le (inv_anti₀ (hμ.trans h2) (by linarith))
  · have h1 : ContinuousOn (fun s : ℝ => χ ‖(s : ℂ) - z‖) (Icc 0 1) :=
      (hχ.continuous.comp (by fun_prop)).continuousOn
    obtain ⟨s, -, hs⟩ := exists_mem_Icc_isFixedPt_of_mapsTo h1 zero_le_one fun s _ => hχ1 _
    have h2 : ψ (s - z) = z := by
      have h3 : χ ‖(s : ℂ) - z‖ = s := hs
      simp only [ψ, h3, sub_sub_cancel]
    refine ⟨s - z, mem_pants.2 ⟨fun h3 => ?_, fun h3 => ?_⟩, ?_⟩
    · rw [h3, hψ2 0 (by simp), sub_zero] at h2
      exact (mem_pants.1 hz).2 h2.symm
    · rw [h3, hψ2 1 (by simp), sub_self] at h2
      exact (mem_pants.1 hz).1 h2.symm
    · show p (ψ (s - z)) = z
      rw [h2]
      exact hpR _ (hμ6.trans_le h)

end FurtherProofs.PropertyP
