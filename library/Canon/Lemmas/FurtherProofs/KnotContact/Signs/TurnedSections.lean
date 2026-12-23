/-
Sections of an operator with one end, seen from a boundary point.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TurnedIndex

/-!
# Sections of operators turned about

A section of an operator with one end becomes one of the operator turned about, in the coordinate
`-1 / z` and in the frame of a boundary point.  It decays at the puncture if it decays at the end,
and near infinity it tends to the first coordinate of its value at the boundary point.

## Main definitions

* `KnotContact.EndOperator.turnedSection`: the section turned about.

## Main results

* `KnotContact.EndOperator.IsFarFrame.turnedSection_mem`: it is admitted.
* `KnotContact.EndOperator.IsFarFrame.operator_turnedSection`: its image.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open ScaledHalfPlane (uniqueDiffOn_upperHalf)

/-- Smooth sections in a smooth frame. -/
theorem contDiffOn_frame_apply {Φ : ℂ → Vec →L[ℂ] Vec} {ξ : ℂ → Vec} {S : Set ℂ}
    (hΦ : ContDiffOn ℝ ∞ Φ S) (hξ : ContDiffOn ℝ ∞ ξ S) :
    ContDiffOn ℝ ∞ (fun z => Φ z (ξ z)) S :=
  ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp_contDiffOn hΦ).clm_apply hξ

/-- The operator in another frame, at a point. -/
theorem dbarOperator_gaugePotential_apply {Φ : ℂ → Vec →L[ℂ] Vec} {B : ℂ → Vec →L[ℝ] Vec}
    {ξ : ℂ → Vec} {z : ℂ} (hΦ : ContDiffOn ℝ ∞ Φ upperHalf) (hz : z ∈ upperHalf)
    (hb : Function.Bijective (Φ z)) (hξ : DifferentiableWithinAt ℝ ξ upperHalf z) :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) (gaugePotential Φ B) ξ z =
      (Φ z).inverse (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B (fun w => Φ w (ξ w)) z) := by
  have h1 : HasFDerivWithinAt (fun w => (Φ w).restrictScalars ℝ)
      (fderivWithin ℝ (fun w => (Φ w).restrictScalars ℝ) upperHalf z) upperHalf z :=
    ((((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp_contDiffOn
      hΦ).differentiableOn (by simp)) z hz).hasFDerivWithinAt
  have h2 : fderivWithin ℝ (fun w => Φ w (ξ w)) upperHalf z = _ :=
    (h1.clm_apply hξ.hasFDerivWithinAt).fderivWithin (uniqueDiffOn_upperHalf z hz)
  have hi := isInvertible_of_bijective hb
  rw [dbarOperator_apply _ _ hz, dbarOperator_apply _ _ hz, h2]
  simp [gaugePotential, hi.inverse_apply_self]
  module

theorem mem_puncturedHalf_zero {z : ℂ} :
    z ∈ puncturedHalf (fun _ : Fin 1 => (0 : ℝ)) ↔ z ∈ upperHalf ∧ z ≠ 0 := by
  simp [puncturedHalf, upperHalf]

theorem pointFrame_of_le {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≤ R) : pointFrame R z = .id ℂ Vec :=
  ContinuousLinearMap.ext fun v => funext fun i => by
    rw [pointFrame_apply, pointExponent_of_le hR (by gcongr)]
    simp

/-- In the frame of a boundary point a map that is smooth there tends to the first coordinate of its
value. -/
theorem isExpDecaying_inverse_pointFrame {ρ : ℝ} (hρ : 0 < ρ) {u : ℂ → Vec}
    (hu : ContDiffOn ℝ ∞ u upperHalf) : IsExpDecaying 1 fun w =>
      (pointFrame (2 * ρ) (Complex.exp w)).inverse (u (invert (Complex.exp w))) -
        headProj (u 0) := by
  let q : Vec →L[ℝ] Vec := .id ℝ Vec - headProj.restrictScalars ℝ
  have hs : ContDiffOn ℝ ∞ (fun w => u (invert (Complex.exp w))) endStrip :=
    (contDiffOn_comp_invert hu).comp Complex.contDiff_exp.contDiffOn fun w hw =>
      ⟨mapsTo_exp_upperHalf hw, Complex.exp_ne_zero w⟩
  have he : ContDiff ℝ ∞ fun w : ℂ => Real.exp (-(w.re / 2)) :=
    (Complex.reCLM.contDiff.div_const 2).neg.exp
  have h2 := (isEndBounded_const 1 (headProj.restrictScalars ℝ)).clm_apply (.inl rfl)
    (isExpDecaying_comp_invert hu) (R := 0) ((hs.sub contDiffOn_const).mono fun w hw => hw.1)
  have h3 := ((isEndBounded_comp_invert hu).clm_comp ((ContinuousLinearMap.lsmul ℝ
    ℝ).flip.comp q)).clm_apply (.inl rfl) isExpDecaying_exp_re (R := 0) he.contDiffOn
  refine (h2.add h3 (R := 0) (R' := 0)
    (((headProj.restrictScalars ℝ).contDiff.comp_contDiffOn (hs.sub contDiffOn_const)).mono
      fun w hw => hw.1)
    ((he.contDiffOn.smul (q.contDiff.comp_contDiffOn hs)).mono fun w hw => hw.1)).congr
      (R := 4 * ρ) fun w hw hR => ?_
  rw [EndOperator.inverse_pointFrame_exp hρ hR]
  change _ - headProj (u 0) = headProj _ + Real.exp _ • (u _ - headProj _)
  rw [map_sub, add_sub_right_comm]

namespace EndOperator

variable {C C' : EndOperator} {r : Vec} {R ρ : ℝ} {Θ : ℂ → Vec →L[ℂ] Vec} {u : ℂ → Vec}

/-- The radial direction satisfies the boundary condition far out. -/
theorem IsCap.radial_mem_range (h : C.IsCap r) (hR : C.IsStatic R) {s : ℝ} (hs : R ≤ |s|) :
    r ∈ range (C.frame s) := by
  obtain ⟨⟨-, η, hη, -, hηr⟩, -⟩ := h.hasIndex
  have h0 : 0 < |s| := hR.1.trans_le hs
  have hc : IsClosed (range (C.frame s)) := (C.frame s).range.closed_of_finiteDimensional
  refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := hηr.exists_norm_lt hε
  set t : ℝ := max 0 (N - Real.log |s|)
  have h1 := hN (Complex.log s + t) (by
    simp [endStrip, Complex.log_im, Complex.arg_nonneg_iff.2, Complex.arg_le_pi]) (by
    rw [one_mul, Complex.add_re, Complex.log_re, Complex.ofReal_re, Complex.norm_real,
      Real.norm_eq_abs]
    linarith [le_max_right 0 (N - Real.log |s|)])
  rw [Complex.exp_add, Complex.exp_log (Complex.ofReal_ne_zero.2 (abs_pos.1 h0)),
    ← Complex.ofReal_exp, ← Complex.ofReal_mul] at h1
  refine ⟨η (s * Real.exp t : ℝ), ?_, by rwa [dist_comm, dist_eq_norm]⟩
  have h2 : 1 ≤ Real.exp t := Real.one_le_exp (le_max_left _ _)
  have h3 : C.frame (s * Real.exp t) = C.frame s := by
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h] at hs h0
      rw [hR.2.1 s hs, hR.2.1 _ (hs.trans (le_mul_of_one_le_right h h2))]
    · rw [abs_of_nonpos h] at hs
      rw [hR.2.2.1 s (by linarith), hR.2.2.1 _ (by nlinarith)]
  exact h3 ▸ hη.2.2.1 _ fun i => i.elim0

/-- A section of an operator in the coordinate and the frame of the operator turned about. -/
def turnedSection (ρ : ℝ) (Θ : ℂ → Vec →L[ℂ] Vec) (u : ℂ → Vec) : ℂ → Vec :=
  (puncturedHalf fun _ : Fin 1 => (0 : ℝ)).indicator fun z =>
    (pointFrame (2 * ρ) z).inverse ((Θ z).inverse (u (invert z)))

/-- Near the puncture only the coordinate changes. -/
theorem IsFarFrame.turnedSection_of_le (hΘ : C'.IsFarFrame ρ Θ) (hρ : 0 < ρ) {z : ℂ}
    (hz : z ∈ upperHalf) (h0 : z ≠ 0) (h : ‖z‖ ≤ ρ) : turnedSection ρ Θ u z = u (invert z) := by
  rw [turnedSection, indicator_of_mem (mem_puncturedHalf_zero.2 ⟨hz, h0⟩), hΘ.eq_id z hz h,
    pointFrame_of_le (by positivity) (by linarith)]
  simp

theorem IsFarFrame.contDiffOn_turnedSection (hΘ : C'.IsFarFrame ρ Θ) (hρ : 0 < ρ)
    (hu : ContDiffOn ℝ ∞ u upperHalf) :
    ContDiffOn ℝ ∞ (turnedSection ρ Θ u) (puncturedHalf fun _ : Fin 1 => (0 : ℝ)) := by
  refine ((contDiffOn_frame_apply (contDiffOn_frame_inverse (contDiff_pointFrame
    (by positivity : 0 < 2 * ρ)).contDiffOn fun z _ => bijective_pointFrame z)
      (contDiffOn_frame_apply ((contDiffOn_frame_inverse hΘ.contDiffOn hΘ.bijective).mono
        sdiff_subset) (contDiffOn_comp_invert hu))).mono ?_).congr fun z hz => indicator_of_mem hz _
  exact fun z hz => mem_puncturedHalf_zero.1 hz

/-- **The operator turned about** on sections in its coordinate and frame. -/
theorem IsFarFrame.operator_turnedSection (hΘ : C'.IsFarFrame ρ Θ) (hρ : 0 < ρ)
    (hu : ContDiffOn ℝ ∞ u upperHalf) {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0) :
    (C'.turned r R ρ Θ).operator (turnedSection ρ Θ u) z =
      (pointFrame (2 * ρ) z).inverse ((Θ z).inverse (invertForm (C'.operator u) z)) := by
  have hz' := mem_puncturedHalf_zero.2 ⟨hz, h0⟩
  have hP := contDiff_pointFrame (R := 2 * ρ) (by positivity)
  have hd {ξ : ℂ → Vec} (hξ : ContDiffOn ℝ ∞ ξ (puncturedHalf fun _ : Fin 1 => (0 : ℝ))) :
      DifferentiableWithinAt ℝ ξ upperHalf z :=
    ((hξ z hz').mono_of_mem_nhdsWithin (puncturedHalf_mem_nhdsWithin hz')).differentiableWithinAt
      (by simp)
  have h1 := hΘ.contDiffOn_turnedSection hρ hu
  have h2 := hd (contDiffOn_frame_apply hP.contDiffOn h1)
  have h3 {w : ℂ} (hw : w ∈ upperHalf) (hw0 : w ≠ 0) :
      Θ w (pointFrame (2 * ρ) w (turnedSection ρ Θ u w)) = u (invert w) := by
    rw [turnedSection, indicator_of_mem (mem_puncturedHalf_zero.2 ⟨hw, hw0⟩),
      (isInvertible_of_bijective (bijective_pointFrame w)).self_apply_inverse,
      (isInvertible_of_bijective (hΘ.bijective w hw)).self_apply_inverse]
  have h4 : (C'.turned r R ρ Θ).operator (turnedSection ρ Θ u) z =
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) (C'.turned r R ρ Θ).potential (turnedSection ρ Θ u) z :=
    (if_pos hz').trans (dbarOperator_apply _ _ hz).symm
  rw [h4, turned, dbarOperator_gaugePotential_apply hP.contDiffOn hz (bijective_pointFrame z)
    (hd h1),
    dbarOperator_gaugePotential_apply hΘ.contDiffOn hz (hΘ.bijective z hz) h2, operator,
    invertForm_dbarOperator hz h0 (hu.differentiableOn (by simp) _ (invert_mem_upperHalf hz)),
    dbarOperator_apply _ _ hz, dbarOperator_apply _ _ hz,
    fderivWithin_congr_of_ne (fun w hw hw0 => h3 hw hw0) hz h0, h3 hz h0]

/-- Sections that decay become sections of the operator turned about. -/
theorem IsFarFrame.turnedSection_mem (hΘ : C'.IsFarFrame ρ Θ) (hρ : 0 < ρ)
    (hF : ContDiff ℝ ∞ C'.frame) (hu : ContDiffOn ℝ ∞ u upperHalf)
    (hb : ∀ s : ℝ, u s ∈ range (C'.frame s)) (hd : IsExpDecaying 1 fun w => u (Complex.exp w)) :
    turnedSection ρ Θ u ∈ (C'.turned r R ρ Θ).sections := by
  obtain ⟨Ψ, hΨ, hΨb, hΨΘ⟩ := hΘ.exists_extension
  have hi {z : ℂ} (hz : z ∈ upperHalf) := isInvertible_of_bijective (hΘ.bijective z hz)
  have h2ρ : 0 < 2 * ρ := by positivity
  refine ⟨fun z hz => indicator_of_notMem hz _, hΘ.contDiffOn_turnedSection hρ hu, fun s hs => ?_,
    fun _ => ?_, ?_⟩
  · have hs0 : s ≠ 0 := hs (0 : Fin 1)
    have hsU : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
    obtain ⟨b, hb⟩ := hb (-1 / s)
    have h1 : turnedSection ρ Θ u s =
        (pointFrame (2 * ρ) s).inverse ((C'.turned r R ρ Θ).frame s b) := by
      rw [turnedSection, indicator_of_mem (mem_puncturedHalf_zero.2 ⟨hsU, by exact_mod_cast hs0⟩),
        invert_ofReal, ← hb]
      rfl
    rw [h1]
    rcases le_total |s| (2 * ρ) with h | h
    · exact ⟨b, by rw [pointFrame_of_le h2ρ (by simpa using h)]; simp⟩
    · have h2 (b : Fin 3 → ℝ) : (C'.turned r R ρ Θ).frame s b = fun i => (b i : ℂ) :=
        (hi hsU).inverse_apply_eq.2 (hΘ.frame_eq s h b)
      refine ⟨fun i => (if i = 0 then 1 else Real.exp (pointExponent (2 * ρ) (‖(s : ℂ)‖ ^ 2)))⁻¹ *
        b i, (((isInvertible_of_bijective (bijective_pointFrame _)).inverse_apply_eq).2 ?_).symm⟩
      rw [h2, h2]
      funext i
      rw [pointFrame_apply]
      split_ifs <;> simp
  · have h1 := (isStripChange_flipStrip (-1) true).isExpDecaying_comp (.inr rfl)
      (f := fun w => u (Complex.exp w)) (R := 0) (by simpa [flipSign] using hd)
      ((contDiffOn_comp_exp hu).mono fun w hw => hw.1)
    refine h1.congr (R := -Real.log ρ) fun w hw hR => ?_
    have h2 : ‖Complex.exp w‖ ≤ ρ := by
      rw [Complex.norm_exp]
      exact ((Real.lt_log_iff_exp_lt hρ).1 (by linarith)).le
    have h3 : turnedSection ρ Θ u (Complex.exp w) = u (invert (Complex.exp w)) :=
      hΘ.turnedSection_of_le hρ (mapsTo_exp_upperHalf hw) (Complex.exp_ne_zero w) h2
    change turnedSection ρ Θ u ((0 : ℝ) + Complex.exp w) = _
    rw [Complex.ofReal_zero, zero_add, h3]
    simp [flipStrip, Complex.exp_sub, invert]
  · let u₁ (ζ : ℂ) : Vec := (Ψ ζ).inverse (u ζ)
    have hu₁ : ContDiffOn ℝ ∞ u₁ upperHalf :=
      contDiffOn_frame_apply (contDiffOn_frame_inverse hΨ hΨb) hu
    have h0 : (0 : ℂ) ∈ upperHalf := by simp [upperHalf]
    obtain ⟨b, hb⟩ := hb 0
    have h1 : u₁ 0 = fun i => (b i : ℂ) := by
      refine (isInvertible_of_bijective (hΨb 0 h0)).inverse_apply_eq.2 ?_
      have h2 : Continuous fun t : ℝ => C'.frame t b := hF.continuous.clm_apply continuous_const
      have h3 : Continuous fun t : ℝ => Ψ t fun i => (b i : ℂ) :=
        (hΨ.continuousOn.comp_continuous Complex.continuous_ofReal fun s => by
          simp [upperHalf]).clm_apply continuous_const
      have h4 := tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] 0)
        ((h2.tendsto 0).mono_left nhdsWithin_le_nhds)
        ((h3.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
      · rw [← Complex.ofReal_zero, ← hb]
        exact h4
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds 0 (inv_pos.2 h2ρ))] with t ht ht'
      have h5 : t ≠ 0 := ht
      rw [mem_ball_zero_iff, Real.norm_eq_abs, lt_inv_comm₀ (abs_pos.2 h5) h2ρ] at ht'
      rw [hΨΘ t (by simp [upperHalf]) (by exact_mod_cast h5), invert_ofReal,
        ← hΘ.frame_eq (-1 / t) (by rw [abs_div, abs_neg, abs_one, one_div]; exact ht'.le)]
      congr 2
      field_simp
    have h4 : b 0 • (C'.turned r R ρ Θ).radial = headProj (u₁ 0) := by
      change b 0 • (Pi.single 0 1 : Vec) = _
      rw [h1]
      refine funext fun i => Fin.cases ?_ (fun j => ?_) i <;> simp [headProj]
    refine ⟨b 0, (isExpDecaying_inverse_pointFrame hρ hu₁).congr (R := 0) fun w hw _ => ?_⟩
    have h5 := Complex.exp_ne_zero w
    rw [h4, turnedSection,
      indicator_of_mem (mem_puncturedHalf_zero.2 ⟨mapsTo_exp_upperHalf hw, h5⟩)]
    simp only [u₁]
    rw [hΨΘ _ (invert_mem_upperHalf (mapsTo_exp_upperHalf hw)) (invert_ne_zero h5),
      invert_invert h5]

end EndOperator

end KnotContact

end
