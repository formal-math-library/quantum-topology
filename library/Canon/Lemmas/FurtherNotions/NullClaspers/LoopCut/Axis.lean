/-
The surgery map of the clasp on the axis through the far ends of its cores.
-/
import Canon.Lemmas.Clasper.HopfClasp

/-!
# The axis of the clasp

The surgery map of the clasp carries the part of the axis beyond the second core onto its part
beyond the first one.

## Main results

* `FurtherNotions.NullClaspers.LoopCut.exists_claspSurgery_axis`
-/

open Set Clasper

noncomputable section

namespace FurtherNotions.NullClaspers.LoopCut

/-- The abscissa, beyond `3`, of the point with coordinates `(0, X)` around the first core of the
clasp. -/
def axisRad (X : ℝ) : ℝ := claspRho X 0 0

/-- The abscissa around the first core grows with the coordinate. -/
theorem strictMonoOn_axisRad : StrictMonoOn axisRad (Icc 0 (11 / 2)) := fun x hx y hy h => by
  have := claspRho_strongMono (τ := 0) (by norm_num) 0 hx hy h.le
  simp only [axisRad]
  linarith

/-- Near the first core the abscissa is that of the polar coordinates. -/
theorem axisRad_of_le {X : ℝ} (h : X ≤ 3 / 2) : axisRad X = X / 20 := by
  simp [axisRad, claspRho, claspTheta_of_le h, claspRadOne]

/-- Near the second core the abscissa is that of the polar coordinates there. -/
theorem axisRad_of_ge {X : ℝ} (h : 5 / 2 ≤ X) : axisRad X = 16 / 5 + (X - 4) / 100 := by
  have h1 : claspOffset 0 = ((6 / 5 : ℝ) : ℂ) := by
    refine Complex.ext ?_ ?_ <;> simp [claspOffset, claspPole, claspRt]
    norm_num
  have h2 : 0 ≤ claspLen X := by rw [claspLen]; linarith
  have h3 : √((6 / 5 : ℝ) ^ 2 + claspLen X ^ 2 - 6 / 5 * (6 / 5)) = claspLen X := by
    rw [show (6 / 5 : ℝ) ^ 2 + claspLen X ^ 2 - 6 / 5 * (6 / 5) = claspLen X ^ 2 by ring,
      Real.sqrt_sq h2]
  rw [axisRad, claspRho, claspTheta_of_ge h, claspRadTwo, h1, Complex.normSq_ofReal]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, map_one, mul_one, Complex.ofReal_re]
  rw [h3, claspLen]
  ring

/-- The abscissa around the first core is continuous. -/
theorem continuousOn_axisRad : ContinuousOn axisRad (Icc 0 (11 / 2)) := fun x hx => by
  have h : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℂ => claspRho p.1 0 0) (x, 0) :=
    contDiffAt_claspRho contDiffAt_fst contDiffAt_const contDiffAt_const (by norm_num) hx.1 hx.2
  exact (ContinuousAt.comp (f := fun y : ℝ => (y, (0 : ℂ))) h.continuousAt
    (by fun_prop)).continuousWithinAt

/-- The points of the axis lie in the sector of the clasp. -/
theorem ofReal_mem_claspSector {X : ℝ} (h0 : 0 < X) (h1 : X < 11 / 2) :
    ((0 : ℝ), (X : ℂ)) ∈ claspSector :=
  ⟨h0, h1, by simpa using claspMu_pos h0⟩

/-- The last map of the clasp carries the imaginary axis to the real one. -/
theorem claspLate_axis (x : ℝ) : claspLate (0, (x : ℂ) * Complex.I) = (0, (x : ℂ)) := by
  have h : claspGamFun (0, (x : ℂ) * Complex.I) = 0 := by simp [claspGamFun]
  have h2 : (claspLate (0, (x : ℂ) * Complex.I)).2 = x := by
    refine Complex.ext ?_ ?_
    · rw [claspLate_snd_re]; simp
    · rw [claspLate_snd_im, h]; simp
  refine Prod.ext ?_ h2
  rw [claspLate_fst, h, h2]
  simp [claspWave]

/-- The chart of the clasp carries the axis to the axis. -/
theorem claspXi_axis {X : ℝ} (h0 : 0 < X) (h1 : X < 11 / 2) :
    claspXi (0, (X : ℂ)) = (0, ((3 + axisRad X : ℝ) : ℂ)) := by
  have hi : claspIndex (0, (X : ℂ)) = 0 := by simp [claspIndex]
  have ha : claspAngle (0, (X : ℂ)) = 0 := by
    rw [claspAngle, hi]
    simp [claspPsi, argLift, claspDirOne, claspDirTwo, claspOffset, claspPole, claspRt]
  have hr : claspRadius (0, (X : ℂ)) = axisRad X := by
    rw [claspRadius, hi, ha]; simp [axisRad]
  have e : claspEarly (0, (X : ℂ)) = (0, ((3 + axisRad X : ℝ) : ℂ) * Complex.I) := by
    refine prod_complex_ext ((claspEarly_fst _).trans hi) ?_ ?_
    · rw [claspEarly_snd_re, hi, ha]; simp [claspPole]
    · rw [claspEarly_snd_im, hi, ha, hr]; simp [claspPole, claspRt]; norm_num
  rw [claspXi_eq_bridge (ofReal_mem_claspSector h0 h1), claspBridge, Function.comp_apply, e,
    claspLate_axis]

/-- Beyond the clasp the axis is fixed. -/
theorem claspSurgery_axis_of_ge {x : ℝ} (hx : 3 + axisRad 5 ≤ x) :
    claspSurgery (0, (x : ℂ)) = (0, (x : ℂ)) := by
  by_cases h : ∃ p ∈ claspDom, claspXi p = (0, (x : ℂ))
  · obtain ⟨p, hp, e⟩ := h
    rw [axisRad_of_ge (by norm_num)] at hx
    have hn : 21 / 20 ≤ ‖p.2‖ := by
      by_contra hn
      rw [not_le] at hn
      rw [claspXi_eq_polar hn] at e
      have h1 := congrArg (fun q : ℝ × ℂ => ‖q.2 - 1‖) e
      simp only [claspPolar, stdTube, add_sub_cancel_left, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real] at h1
      have h2 := Complex.abs_re_le_norm ((‖p.2‖ : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I)))
      rw [norm_claspPolar_arg] at h2
      have h3 := abs_le.1 (h2.trans hn.le)
      have h4 : ‖(x : ℂ) - 1‖ = x - 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
      rw [h4, Real.norm_eq_abs, abs_of_pos (by linarith)] at h1
      linarith
    have hs := mem_claspSector_of_le_norm hp.2 hn
    have e' := e
    rw [claspXi_eq_bridge hs, claspBridge, Function.comp_apply, ← claspLate_axis] at e
    have e2 := claspLate_injOn (show 1 < (claspEarly p).2.im by
      linarith [two_lt_claspEarly_im hs]) (show 1 < ((x : ℂ) * Complex.I).im by
        simp; linarith) e
    have hi : claspIndex p = 0 := (claspEarly_fst p).symm.trans (congrArg Prod.fst e2)
    have hr := claspRadius_pos hs
    have h1 := congrArg (fun q : ℝ × ℂ => q.2.re) e2
    have h2 := congrArg (fun q : ℝ × ℂ => q.2.im) e2
    simp only [claspEarly_snd_re, claspEarly_snd_im, hi] at h1 h2
    simp [claspPole, claspRt, hr.ne'] at h1 h2
    have h3 : Real.cos (claspAngle p) = 1 := by
      have h4 := Real.sin_sq_add_cos_sq (claspAngle p)
      rw [h1] at h4
      have h5 : 0 < Real.cos (claspAngle p) := by
        by_contra h5
        nlinarith [not_lt.1 h5]
      nlinarith
    have h4 : claspRadius p = axisRad p.2.re := by
      have h5 : Complex.exp ((claspAngle p : ℂ) * Complex.I) = 1 := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h1, h3]
        simp
      rw [claspRadius, hi, axisRad, claspRho, claspRho, h5]
      simp
    have h5 : 5 ≤ p.2.re := by
      by_contra h5
      have h6 := strictMonoOn_axisRad ⟨hs.1.le, hs.2.1.le⟩ (by norm_num) (not_le.1 h5)
      rw [axisRad_of_ge (X := 5) (by norm_num)] at h6
      rw [h3, mul_one, h4] at h2
      linarith
    have h6 : claspSlide p = p := prod_complex_ext rfl
      ((claspSlide_snd_re p).trans (slideRe_of_ge _ h5)) (claspSlide_snd_im p)
    rw [← e', claspSurgery_claspXi hp, h6]
  · exact claspSurgery_of_not_mem h

/-- Beyond the second core, the axis is carried onto its part beyond the first core. -/
theorem exists_claspSurgery_axis {δ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 5) (hx : 3 + δ / 20 ≤ x) :
    ∃ x', 31 / 5 + δ / 100 ≤ x' ∧ claspSurgery (0, (x' : ℂ)) = (0, (x : ℂ)) := by
  rcases le_or_gt (3 + axisRad 5) x with h | h
  · refine ⟨x, ?_, claspSurgery_axis_of_ge h⟩
    rw [axisRad_of_ge (by norm_num)] at h
    linarith
  · have h1 := intermediate_value_Icc (show δ ≤ 5 by linarith)
      (continuousOn_axisRad.mono (Icc_subset_Icc hδ.le (by norm_num)))
    rw [axisRad_of_le (X := δ) (by linarith)] at h1
    obtain ⟨Y, hY, hYx⟩ := h1 (show x - 3 ∈ Icc (δ / 20) (axisRad 5) from
      ⟨by linarith, by linarith⟩)
    obtain ⟨X, hX⟩ := exists_slideRe_eq Y 0
    have h2 : 4 + δ ≤ X := by
      by_contra h2
      have h3 := slideRe_strongMono 0 (not_le.1 h2).le
      rw [hX, slideRe, slideWeight_of_le (by norm_num), slideEta_of_mem (by linarith)
        (by linarith)] at h3
      linarith [hY.1, not_le.1 h2]
    have h3 : X ≤ 5 := by
      by_contra h3
      rw [slideRe_of_ge _ (not_le.1 h3).le] at hX
      linarith [hY.2]
    refine ⟨3 + axisRad X, ?_, ?_⟩
    · rw [axisRad_of_ge (by linarith)]
      linarith
    · rw [← claspXi_axis (by linarith) (by linarith), claspSurgery_claspXi
        ⟨by simpa using (show X ≠ 0 by linarith), .inr ⟨by simp; linarith, by simp; linarith,
          by simp⟩⟩]
      have h4 : claspSlide (0, (X : ℂ)) = (0, (Y : ℂ)) :=
        prod_complex_ext rfl ((claspSlide_snd_re _).trans (by simpa using hX))
          ((claspSlide_snd_im _).trans (by simp))
      rw [h4, claspXi_axis (hδ.trans_le hY.1) (by linarith [hY.2]), hYx, add_sub_cancel]

end FurtherNotions.NullClaspers.LoopCut

end
