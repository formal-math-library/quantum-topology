/-
The ends of an operator turned about.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FarTerms
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NeckImage

/-!
# The ends of an operator turned about

Turned about, an operator with one end becomes a problem with one puncture, at the origin.  There it
is the opposite operator, and at infinity it tends to the operator of a boundary point.

## Main results

* `KnotContact.EndOperator.IsOpposite.hasEnds_turned`: the ends.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.EndOperator

variable {C C' : EndOperator} {r : Vec} {R ρ : ℝ} {Θ : ℂ → Vec →L[ℂ] Vec}

/-- The term of order zero at the end, in the coordinate of the strip. -/
theorem IsStatic.conj_exp_smul_potential (h : C.IsStatic R) {w : ℂ} (hw : w ∈ endStrip)
    (hR : R ≤ Real.exp w.re) : (starRingEnd ℂ) (Complex.exp w) • C.potential (Complex.exp w) =
      (starRingEnd ℂ) (R * Complex.exp (w.im * Complex.I)) •
        C.potential (R * Complex.exp (w.im * Complex.I)) := by
  have h1 : Complex.exp w = Real.exp w.re * Complex.exp (w.im * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have h2 : Complex.exp (w.im * Complex.I) ∈ upperHalf := by
    rw [upperHalf, mem_ofPred_eq, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_mem_Icc hw
  have h3 := h.smul_potential_eq (h.mono hR) h2 (Complex.norm_exp_ofReal_mul_I _)
  rw [h1, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, mul_comm, mul_smul,
    mul_comm (R : ℂ) ((starRingEnd ℂ) _), mul_smul]
  exact congrArg (_ • ·) h3

private theorem conj_smul_invertForm (B : ℂ → Vec →L[ℝ] Vec) {z : ℂ} (hz : z ≠ 0) :
    (starRingEnd ℂ) z • invertForm B z = -((starRingEnd ℂ) (invert z) • B (invert z)) := by
  have h : (starRingEnd ℂ) z ≠ 0 := by simpa using hz
  rw [invertForm, smul_smul]
  refine (congrArg (· • B (invert z)) ?_).trans
    (neg_smul ((starRingEnd ℂ) (invert z)) (B (invert z)))
  rw [invert, map_div₀, map_neg, map_one]
  field_simp

/-- Up to the radius `ρ` the term of order zero is only turned about. -/
theorem IsFarFrame.potential_turned (hΘ : C'.IsFarFrame ρ Θ) (hρ : 0 < ρ) {z : ℂ}
    (hz : z ∈ upperHalf) (hzρ : ‖z‖ < ρ) :
    (C'.turned r R ρ Θ).potential z = invertForm C'.potential z := by
  have h1 : ∀ᶠ w in 𝓝[upperHalf] z, w ∈ upperHalf ∧ ‖w‖ < ρ :=
    eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_norm continuous_const).mem_nhds hzρ))
  refine (gaugePotential_of_eventuallyEq hz (h1.mono fun w hw => ?_)).trans
    (gaugePotential_of_eventuallyEq hz (h1.mono fun w hw => hΘ.eq_id w hw.1 hw.2.le))
  rw [pointFrame, pointExponent_of_le (by positivity) (by nlinarith [norm_nonneg w, hw.2]),
    Real.exp_zero, one_smul, add_sub_cancel]

/-- **The ends** of an operator turned about. -/
theorem IsOpposite.hasEnds_turned (h : C.IsOpposite C' R) (hC : C'.IsCap r) (hρ : 1 ≤ ρ)
    (hRρ : 1 ≤ ρ * R) (hΘ : C'.IsFarFrame ρ Θ) :
    (C'.turned r R ρ Θ).HasEnds (pointOperator (2 * ρ)) fun _ => C where
  contDiffOn_frame := by
    have h1 : ContDiffOn ℝ ∞ (fun s : ℝ => (Θ s).inverse) {s | ∀ i : Fin 1, s ≠ 0} :=
      (contDiffOn_frame_inverse hΘ.contDiffOn hΘ.bijective).comp
        Complex.ofRealCLM.contDiff.contDiffOn fun s _ => by simp [upperHalf]
    have h2 : ContDiffOn ℝ ∞ (fun s : ℝ => C'.frame (-1 / s)) {s | ∀ i : Fin 1, s ≠ 0} :=
      hC.isFramed.1.comp_contDiffOn (contDiffOn_const.div contDiffOn_id fun s hs => hs 0)
    exact ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp_contDiffOn
      h1).clm_comp h2
  totallyReal s hs := by
    obtain ⟨e, he⟩ := isInvertible_of_bijective (hΘ.bijective s (by simp [upperHalf]))
    have h1 := (hC.isFramed.2.1 (-1 / s)).map' e.symm.toLinearEquiv.toLinearMap (LinearEquiv.ker _)
    have h2 (v : Fin 3 → ℝ) : (C'.turned r R ρ Θ).frame s v = e.symm (C'.frame (-1 / s) v) := by
      rw [← ContinuousLinearEquiv.coe_coe, ← ContinuousLinearMap.inverse_equiv, he]
      rfl
    simp only [h2]
    exact h1
  top := by
    obtain ⟨R', hR'⟩ := (isCap_pointOperator (R := 2 * ρ) (by linarith)).exists_isStatic
    have h1 (s : ℝ) (hs : 2 * ρ ≤ |s|) (s' : ℝ) :
        (C'.turned r R ρ Θ).frame s = (pointOperator (2 * ρ)).frame s' :=
      ContinuousLinearMap.ext fun v => by
        refine (congrArg (Θ s).inverse (hΘ.frame_eq s hs v)).trans ?_
        exact (isInvertible_of_bijective
          (hΘ.bijective s (by simp [upperHalf]))).inverse_apply_self _
    have h2 {w : ℂ} (h : 2 * ρ < 1 * w.re) : 2 * ρ < Real.exp w.re := by
      linarith [Real.add_one_le_exp w.re]
    refine ⟨R', hR', (isExpDecaying_zero 1).congr (R := 2 * ρ) fun w _ h => ?_,
      (isExpDecaying_zero 1).congr (R := 2 * ρ) fun w _ h => ?_,
      (hΘ.isExpDecaying_potential (r := r) (R := R) hC.isFramed.2.2.1 (by linarith)).congr
        (R := R') fun w hw h => ?_⟩
    · rw [h1 _ (by simpa [abs_of_pos (Real.exp_pos _)] using (h2 h).le) R', sub_self]
    · rw [h1 _ (by simpa [abs_of_pos (Real.exp_pos _)] using (h2 h).le) (-R'), sub_self]
    · rw [← hR'.conj_exp_smul_potential hw (by linarith [Real.add_one_le_exp w.re]), smul_sub,
        Complex.ofReal_zero, zero_add]
  hasEnd i := by
    have hR := h.isStatic.1
    have h1 {w : ℂ} (h : R < -1 * w.re) : R < (Real.exp w.re)⁻¹ ∧ Real.exp w.re < ρ := by
      have h2 : R < (Real.exp w.re)⁻¹ := by
        rw [← Real.exp_neg]
        linarith [Real.add_one_le_exp (-w.re)]
      refine ⟨h2, lt_of_mul_lt_mul_right ?_ hR.le⟩
      rw [lt_inv_comm₀ hR (Real.exp_pos _)] at h2
      calc Real.exp w.re * R < R⁻¹ * R := mul_lt_mul_of_pos_right h2 hR
        _ = 1 := inv_mul_cancel₀ hR.ne'
        _ ≤ ρ * R := hRρ
    have h2 (s : ℝ) (hs : |s| ≤ ρ) : (C'.turned r R ρ Θ).frame s = C'.frame (-1 / s) := by
      have h3 := hΘ.eq_id s (by simp [upperHalf]) (by simpa using hs)
      ext v : 1
      change (Θ s).inverse _ = _
      rw [h3, ContinuousLinearMap.inverse_id]
      rfl
    refine ⟨R, h.isStatic, (isExpDecaying_zero _).congr (R := R) fun w _ hw => ?_,
      (isExpDecaying_zero _).congr (R := R) fun w _ hw => ?_,
      (isExpDecaying_zero _).congr (R := R) fun w hw hwR => ?_⟩
    · obtain ⟨h3, h4⟩ := h1 hw
      change (C'.turned r R ρ Θ).frame (0 + Real.exp w.re) - _ = 0
      rw [zero_add, h2 _ (by rw [abs_of_pos (Real.exp_pos _)]; exact h4.le),
        h.isStatic_turned.2.2.1 _ (by rw [neg_div, one_div]; linarith), h.frame_right, sub_self]
    · obtain ⟨h3, h4⟩ := h1 hw
      change (C'.turned r R ρ Θ).frame (0 - Real.exp w.re) - _ = 0
      rw [zero_sub, h2 _ (by rw [abs_neg, abs_of_pos (Real.exp_pos _)]; exact h4.le),
        h.isStatic_turned.2.1 _ (by rw [neg_div_neg_eq, one_div]; exact h3.le), h.frame_left,
        sub_self]
    · obtain ⟨h3, h4⟩ := h1 hwR
      have h5 : Real.pi * Complex.I - w ∈ endStrip := flipStrip_mem true hw
      have h6 := h.isStatic_turned.conj_exp_smul_potential h5 (by
        simpa [Real.exp_neg] using h3.le)
      have h7 (w : ℂ) : Complex.exp (Real.pi * Complex.I - w) = invert (Complex.exp w) := by
        rw [Complex.exp_sub, Complex.exp_pi_mul_I, invert]
      set u := Complex.exp (w.im * Complex.I)
      have h8 : Complex.exp ((Real.pi * Complex.I - w).im * Complex.I) = invert u := by
        rw [← h7]
        congr 1
        simp
        ring
      have h9 := h.potential u (by
        rw [upperHalf, mem_ofPred_eq, Complex.exp_ofReal_mul_I_im]
        exact Real.sin_nonneg_of_mem_Icc hw) (Complex.norm_exp_ofReal_mul_I _)
      change _ • (C'.turned r R ρ Θ).potential ((0 : ℝ) + Complex.exp w) - _ = 0
      rw [Complex.ofReal_zero, zero_add, hΘ.potential_turned (by linarith)
        (by simpa using add_exp_mem hw 0) (by rwa [Complex.norm_exp]),
        conj_smul_invertForm _ (Complex.exp_ne_zero w), ← h7, h6, h8, h9, map_mul, map_mul,
        Complex.conj_ofReal, mul_smul, mul_smul, conj_smul_invertForm _ (Complex.exp_ne_zero _),
        smul_neg, sub_self]
  image_eq_zero := by
    obtain ⟨η, hη, h1⟩ := hC.exists_invertForm_eq_zero h.isStatic_turned
    refine ⟨η, hη, fun j z hz => h1 z (hz.imp_right ?_)⟩
    rintro ⟨i, hi⟩
    simpa [turned] using hi

end KnotContact.EndOperator

end
