/-
The index of an operator turned about.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CobordismIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugeChange
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TurnedEnds

/-!
# The index of an operator turned about

Turned about, an operator with one end becomes a problem with one puncture, at the origin.  Its
gauge there is that of the operator, in the coordinate `-1 / z`, and near infinity it is a constant
real frame.  So one end is turned about, the other one is that of a boundary point, and with
translation at the neck as added unknown the index is the same.

## Main results

* `KnotContact.EndOperator.IsFarFrame.hasRadial`: radial sections.
* `KnotContact.EndOperator.IsFarFrame.exists_isGaugedBy`: the gauge.
* `KnotContact.EndOperator.IsCap.hasIndex_turned`: the index.
-/

open Set Filter Topology
open scoped ContDiff
open FloerAnalysis (CR.realSubspace)

noncomputable section

namespace KnotContact

open ScaledHalfPlane (consTerm consTerm_apply)

variable {C' : EndOperator} {r : Vec} {R ρ : ℝ} {Θ : ℂ → Vec →L[ℂ] Vec}

theorem isStripChange_flipStrip (σ : ℝ) (b : Bool) : IsStripChange σ b (flipStrip b) :=
  ⟨⟨0, fun _ hw => flipStrip_mem b hw.1⟩, ⟨0, (contDiff_flipStrip b).contDiffOn⟩, 0, by
    simpa using isExpDecaying_zero σ⟩

theorem exp_flipStrip (w : ℂ) : Complex.exp (flipStrip true w) = invert (Complex.exp w) := by
  simp [flipStrip, invert, Complex.exp_sub]

theorem norm_exp_lt (hρ : 0 < ρ) {w : ℂ} (h : -Real.log ρ < -1 * w.re) : ‖Complex.exp w‖ < ρ := by
  rw [Complex.norm_exp, ← Real.lt_log_iff_exp_lt hρ]
  linarith

theorem neckVariation_of_le (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≤ R) : neckVariation r R z = 0 := by
  rw [neckVariation, Real.smoothTransition.zero_of_nonpos, zero_smul]
  rwa [sub_nonpos, div_le_one hR]

theorem neckVariation_of_ge (hR : 0 < R) {z : ℂ} (hz : 2 * R ≤ ‖z‖) : neckVariation r R z = r := by
  rw [neckVariation, Real.smoothTransition.one_of_one_le, one_smul]
  rw [le_sub_iff_add_le, le_div_iff₀ hR]
  linarith

theorem contDiff_neckVariation (hR : 0 < R) : ContDiff ℝ ∞ (neckVariation r R) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with z hz using
      neckVariation_of_le hR (mem_ball_zero_iff.1 hz).le
  · exact (Real.smoothTransition.contDiff.contDiffAt.comp z
      (((contDiffAt_norm ℝ hz).div_const R).sub contDiffAt_const)).smul contDiffAt_const

/-- A constant change of frame. -/
theorem gaugePotential_const (A : Vec →L[ℂ] Vec) (B : ℂ → Vec →L[ℝ] Vec) (z : ℂ) :
    gaugePotential (fun _ => A) B z =
      (A.inverse.restrictScalars ℝ).comp ((B z).comp (A.restrictScalars ℝ)) :=
  ContinuousLinearMap.ext fun v => by simp [gaugePotential]

/-- The end of a boundary point in a constant real frame. -/
theorem isSlowEnd_half_conj {A : Vec →L[ℂ] Vec} (hA : Function.Bijective A)
    (hr : ∀ a ∈ CR.realSubspace 3, A a ∈ CR.realSubspace 3) :
    IsSlowEnd (fun _ => (A.inverse.restrictScalars ℝ).comp
      ((consTerm 0 (fun _ => (1 / 2 : ℝ) • .id ℝ (Fin 2 → ℂ)) 0).comp (A.restrictScalars ℝ))) 3 :=
  (isSlowEnd_half.of_real (H := fun _ => A) contDiff_const (fun _ => hA) fun _ => hr).congr
    fun θ _ => ContinuousLinearMap.ext fun v => by simp [consTerm_apply]

/-- A field of frames that is real at the real points near the origin is real there, too. -/
theorem image_realSubspace_zero {H : ℂ → Vec →L[ℂ] Vec} (hH : ContDiffOn ℝ ∞ H upperHalf)
    (hb : ∀ z ∈ upperHalf, Function.Bijective (H z)) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t : ℝ, t ≠ 0 → |t| ≤ ε → H t '' CR.realSubspace 3 = CR.realSubspace 3) :
    H 0 '' CR.realSubspace 3 = CR.realSubspace 3 := by
  have hr (t : ℝ) : (t : ℂ) ∈ upperHalf := by simp [upperHalf]
  have h1 {K : ℂ → Vec →L[ℂ] Vec} (hK : ContDiffOn ℝ ∞ K upperHalf) {a : Vec}
      (h : ∀ t : ℝ, t ≠ 0 → |t| ≤ ε → K t a ∈ CR.realSubspace 3) : K 0 a ∈ CR.realSubspace 3 := by
    have h2 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[upperHalf] ((0 : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto 0).mono_left
        nhdsWithin_le_nhds, .of_forall hr⟩
    refine (Submodule.closed_of_finiteDimensional (CR.realSubspace 3)).mem_of_tendsto
      (((ContinuousLinearMap.apply ℂ Vec a).continuous.tendsto _).comp
        ((hK.continuousOn _ (hr 0)).tendsto.comp h2)) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds (0 : ℝ) hε)] with t ht ht'
    exact h t ht (by simpa using ht')
  refine Subset.antisymm (image_subset_iff.2 fun a ha => h1 hH fun t ht ht' =>
    (h t ht ht').le (mem_image_of_mem _ ha)) fun a ha =>
      ⟨(H 0).inverse a, h1 (contDiffOn_frame_inverse hH hb) fun t ht ht' => ?_,
        (isInvertible_of_bijective (hb 0 (by simp [upperHalf]))).self_apply_inverse a⟩
  obtain ⟨b, hb', rfl⟩ := (h t ht ht').ge ha
  rwa [(isInvertible_of_bijective (hb t (hr t))).inverse_apply_self]

namespace EndOperator

theorem puncturedHalf_turned : puncturedHalf (C'.turned r R ρ Θ).puncture = upperHalf \ {0} := by
  ext z
  simp [puncturedHalf, turned, upperHalf]

namespace IsFarFrame

variable (hΘ : C'.IsFarFrame ρ Θ)
include hΘ

/-- Beyond the radius `2 * ρ` the boundary condition is real. -/
theorem range_frame {s : ℝ} (hs : 2 * ρ ≤ |s|) :
    range ((C'.turned r R ρ Θ).frame s) = CR.realSubspace 3 := by
  rw [← range_frame_pointOperator (R := ρ) s]
  refine congrArg range (funext fun v => (congrArg _ (hΘ.frame_eq s hs v)).trans ?_)
  exact (isInvertible_of_bijective (hΘ.bijective s (by simp [upperHalf]))).inverse_apply_self _

theorem contDiffOn_sub (hC : ContDiffOn ℝ ∞ C'.potential upperHalf) (hρ : 0 < ρ) :
    ContDiffOn ℝ ∞ (fun w => (starRingEnd ℂ) (Complex.exp w) •
      ((C'.turned r R ρ Θ).potential (Complex.exp w) -
        (pointOperator (2 * ρ)).potential (Complex.exp w))) endStrip :=
  contDiff_conj_exp.contDiffOn.smul (((hΘ.contDiffOn_potential hC hρ).comp
    Complex.contDiff_exp.contDiffOn fun w hw =>
      ⟨mapsTo_exp_upperHalf hw, Complex.exp_ne_zero w⟩).sub
        ((contDiffOn_gaugePotential_pointFrame (by positivity)).comp Complex.contDiff_exp.contDiffOn
          fun w hw => mapsTo_exp_upperHalf hw))

/-- **Radial sections** of an operator turned about. -/
theorem hasRadial (hC : ContDiffOn ℝ ∞ C'.potential upperHalf) (hρ : 0 < ρ) :
    (C'.turned r R ρ Θ).HasRadial := by
  have h2ρ : 0 < 2 * ρ := by positivity
  set e : Vec := Pi.single 0 1
  set η : ℂ → Vec := upperHalf.indicator (neckVariation e (2 * ρ))
  have hη {z : ℂ} (hz : z ∈ upperHalf) : η z = neckVariation e (2 * ρ) z := indicator_of_mem hz _
  have h0 {z : ℂ} (hz : ‖z‖ ≤ 2 * ρ) : η z = 0 := by
    by_cases h : z ∈ upperHalf
    exacts [(hη h).trans (neckVariation_of_le h2ρ hz), indicator_of_notMem h _]
  have hs : ContDiffOn ℝ ∞ η (upperHalf \ {0}) :=
    (contDiff_neckVariation h2ρ).contDiffOn.congr fun z hz => hη hz.1
  have hfar {w : ℂ} (hw : w ∈ endStrip) (h : 4 * ρ < 1 * w.re) : η (Complex.exp w) = e := by
    obtain ⟨h1, h2⟩ := exp_mem_far hw h
    exact (hη h1).trans (neckVariation_of_ge h2ρ (by linarith))
  have hlim : IsExpDecaying 1 fun w => η (Complex.exp w) - e :=
    (isExpDecaying_zero 1).congr_of_lt (R := 4 * ρ) fun w hw h => by rw [hfar hw h, sub_self]
  refine ⟨by simp [turned], η, ⟨fun z hz => ?_, puncturedHalf_turned ▸ hs, fun s _ => ?_,
    fun i => ?_, 1, by simpa [turned] using hlim⟩, ⟨fun z hz => if_neg hz, contDiffOn_dbarOperator
      (puncturedHalf_turned ▸ hΘ.contDiffOn_potential hC hρ) (puncturedHalf_turned ▸ hs),
        fun i => ?_, ?_⟩, hlim⟩
  · rcases eq_or_ne z 0 with rfl | hz0
    · exact h0 (by simpa using hρ.le)
    · exact indicator_of_notMem (fun h => hz (puncturedHalf_turned.ge ⟨h, hz0⟩)) _
  · rcases le_or_gt |s| (2 * ρ) with h | h
    · exact ⟨0, (map_zero _).trans (h0 (by simpa using h)).symm⟩
    · rw [hΘ.range_frame h.le, hη (by simp [upperHalf])]
      refine (CR.realSubspace 3).smul_mem _ fun i => ?_
      rcases eq_or_ne i 0 with rfl | hi <;> simp [e, *]
  · refine (isExpDecaying_zero _).congr_of_lt (R := -Real.log ρ) fun w hw h => h0 ?_
    have h1 := norm_exp_lt hρ h
    simp only [turned, Complex.ofReal_zero, zero_add]
    linarith
  · refine (isExpDecaying_zero _).congr_of_lt (R := -Real.log ρ) fun w hw h => ?_
    have h1 : η =ᶠ[𝓝 (Complex.exp w)] 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (norm_exp_lt hρ h)]
        with z hz
      exact h0 (by linarith [show ‖z‖ < ρ from hz])
    have h2 : ((C'.turned r R ρ Θ).puncture i : ℂ) + Complex.exp w = Complex.exp w := by
      simp [turned]
    rw [h2, DiscProblem.operator, dbarOperator_congr h1, dbarOperator_zero, Pi.zero_apply,
      smul_zero]
  · refine ((isEndBounded_const 1 (ContinuousLinearMap.apply ℝ Vec e)).clm_apply (.inl rfl)
      (hΘ.isExpDecaying_potential (r := r) (R := R) hC hρ) (R := 0)
        ((hΘ.contDiffOn_sub hC hρ).mono fun w hw => hw.1)).congr_of_lt (R := 4 * ρ)
          fun w hw h => ?_
    obtain ⟨h1, h2⟩ := exp_mem_far hw h
    have h3 : η =ᶠ[𝓝[upperHalf] Complex.exp w] fun _ => e := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const continuous_norm).mem_nhds h2)] with z hz hz'
      exact (hη hz).trans (neckVariation_of_ge h2ρ (by linarith [show 4 * ρ < ‖z‖ from hz']))
    have h4 : (pointOperator (2 * ρ)).potential (Complex.exp w) e = 0 :=
      (gaugePotential_pointFrame h2ρ h1 e).trans (by simp [e, headProj])
    change (starRingEnd ℂ) (Complex.exp w) • dbarOperator _ _ _ _ =
      (starRingEnd ℂ) (Complex.exp w) • ((C'.turned r R ρ Θ).potential (Complex.exp w) e -
        (pointOperator (2 * ρ)).potential (Complex.exp w) e)
    rw [dbarOperator, if_pos (puncturedHalf_turned.ge ⟨h1, Complex.exp_ne_zero w⟩),
      h3.fderivWithin_eq (hfar hw h), fderivWithin_const_apply, h4, hfar hw h]
    simp

/-- **The gauge** of an operator turned about. -/
theorem exists_isGaugedBy (hρ : 0 < ρ) {Φ : ℂ → Vec →L[ℂ] Vec}
    {T : Option (Fin 0) → ℝ → Vec →L[ℝ] Vec} (h : (C'.toProblem.problem r).IsGaugedBy Φ T) :
    ∃ (Φ' : ℂ → Vec →L[ℂ] Vec) (A : Vec →L[ℂ] Vec), Function.Bijective A ∧
      (∀ a ∈ CR.realSubspace 3, A a ∈ CR.realSubspace 3) ∧
        (C'.turned r R ρ Θ).IsGaugedBy Φ' fun e => e.elim
          (fun _ => (A.inverse.restrictScalars ℝ).comp
            ((consTerm 0 (fun _ => (1 / 2 : ℝ) • .id ℝ (Fin 2 → ℂ)) 0).comp (A.restrictScalars ℝ)))
          fun _ => flipTerm true (T none) := by
  obtain ⟨Ψ, hΨ, hΨb, hΨΘ⟩ := hΘ.exists_extension
  have hΦ : ContDiffOn ℝ ∞ Φ upperHalf := puncturedHalf_elim0 ▸ h.contDiffOn
  have hΦb (z : ℂ) (hz : z ∈ upperHalf) : Function.Bijective (Φ z) :=
    h.bijective z (puncturedHalf_elim0.ge hz)
  have hC : ContDiffOn ℝ ∞ C'.potential upperHalf := puncturedHalf_elim0 ▸ h.contDiffOn_potential
  have hr (t : ℝ) : (t : ℂ) ∈ upperHalf := by simp [upperHalf]
  -- the gauge in the coordinate `-1 / z` extends to the point at infinity
  set H : ℂ → Vec →L[ℂ] Vec := fun ζ => (Ψ ζ).inverse.comp (Φ ζ)
  have hH : ContDiffOn ℝ ∞ H upperHalf := contDiffOn_comp (contDiffOn_frame_inverse hΨ hΨb) hΦ
  have hHb (z : ℂ) (hz : z ∈ upperHalf) : Function.Bijective (H z) :=
    (isInvertible_of_bijective (hΨb z hz)).inverse.bijective.comp (hΦb z hz)
  have hHΦ {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0) :
      H (invert z) = (Θ z).inverse.comp (Φ (invert z)) := by
    simp only [H]
    rw [hΨΘ _ (invert_mem_upperHalf hz) (invert_ne_zero h0), invert_invert h0]
  have h1 (s : ℝ) (hs : s ≠ 0) :
      range ((C'.turned r R ρ Θ).frame s) = H (invert s) '' CR.realSubspace 3 := by
    have h2 : range (C'.frame (-1 / s)) = Φ (-1 / s : ℝ) '' CR.realSubspace 3 :=
      h.range_frame _ fun i => i.elim0
    change range ((Θ s).inverse ∘ C'.frame (-1 / s)) = _
    rw [range_comp, h2, image_image, hHΦ (hr s) (by exact_mod_cast hs), invert_ofReal]
    rfl
  have h2 (t : ℝ) (h0 : t ≠ 0) (ht : |t| ≤ (2 * ρ)⁻¹) :
      H t '' CR.realSubspace 3 = CR.realSubspace 3 := by
    have h3 : invert ((-1 / t : ℝ) : ℂ) = t := by
      rw [← invert_ofReal, invert_invert (by exact_mod_cast h0)]
    rw [← h3, ← h1 _ (by simpa using h0), hΘ.range_frame]
    rw [abs_div, abs_neg, abs_one, one_div]
    exact (le_inv_comm₀ (by positivity) (abs_pos.2 h0)).2 ht
  have h3 := image_realSubspace_zero hH hHb (by positivity) h2
  -- it is made constant far out
  let c (z : ℂ) : ℝ := Real.smoothTransition (2 - ‖z‖ ^ 2 / (2 * ρ) ^ 2)
  have hc : ContDiff ℝ ∞ c := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))
  have hc0 (z : ℂ) : 0 ≤ c z := Real.smoothTransition.nonneg _
  have hc1 {z : ℂ} (hz : ‖z‖ ≤ 2 * ρ) : c z = 1 := Real.smoothTransition.one_of_one_le (by
    have : ‖z‖ ^ 2 / (2 * ρ) ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (by gcongr)
    linarith)
  have hcm {z : ℂ} (hz : z ∈ upperHalf) : c z • invert z ∈ upperHalf := by
    simpa [upperHalf] using mul_nonneg (hc0 z) (invert_mem_upperHalf hz)
  let Φ' (z : ℂ) : Vec →L[ℂ] Vec := H (c z • invert z)
  have hfar {z : ℂ} (hz : 4 * ρ ≤ ‖z‖) : Φ' z = H 0 := by
    have : 2 ≤ ‖z‖ ^ 2 / (2 * ρ) ^ 2 := (le_div_iff₀ (by positivity)).2 (by nlinarith)
    simp only [Φ', c]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  have hnear {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0) (hzρ : ‖z‖ < ρ) : Φ' z = Φ (invert z) := by
    simp only [Φ']
    rw [hc1 (by linarith), one_smul, hHΦ hz h0, hΘ.eq_id z hz hzρ.le,
      ContinuousLinearMap.inverse_id]
    rfl
  have h4 {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0) (hzρ : ‖z‖ < ρ) :
      gaugePotential Φ' (C'.turned r R ρ Θ).potential z =
        invertForm (gaugePotential Φ C'.potential) z := by
    have h5 : Φ' =ᶠ[𝓝[upperHalf] z] fun z => Φ (invert z) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_norm continuous_const).mem_nhds hzρ),
        mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)] with w hw hw' hw0 using hnear hw hw0 hw'
    rw [gaugePotential_of_eventuallyEq' hz h5, ← gaugePotential_invert hΦ (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) hz h0, gaugePotential, gaugePotential, hΘ.potential_turned hρ hz hzρ]
  have hp (i) (z : ℂ) : (C'.turned r R ρ Θ).puncture i + z = z := by simp [turned]
  have hσ : flipSign true (-1) = 1 := neg_neg 1
  refine ⟨Φ', H 0, hHb 0 (by simpa using hr 0), fun a ha => h3.le (mem_image_of_mem _ ha), {
    injective_puncture := fun i j _ => Subsingleton.elim (α := Fin 1) i j
    contDiffOn_potential := puncturedHalf_turned ▸ hΘ.contDiffOn_potential hC hρ
    contDiffOn := puncturedHalf_turned ▸ hH.comp (hc.contDiffOn.smul fun z hz =>
      (contDiffAt_invert hz.2).contDiffWithinAt) fun z hz => hcm hz.1
    bijective := fun z hz => hHb _ (hcm hz.1)
    range_frame := fun s hs => ?_
    contDiffOn_term := ?_
    limit := fun i => ?_
    limit_top := ⟨fun _ => H 0, contDiffOn_const, fun _ _ => hHb 0 (by simpa using hr 0),
      (isExpDecaying_zero 1).congr_of_lt (R := 4 * ρ) fun w hw h => by
        rw [hfar (exp_mem_far hw h).2.le, sub_self]⟩
    term := fun i => ?_
    term_top := ?_ }⟩
  · rcases le_or_gt |s| (2 * ρ) with h5 | h5
    · simp only [Φ']
      rw [hc1 (by simpa using h5), one_smul, h1 s (hs (0 : Fin 1))]
    · have h6 : Φ' s = H (c s * (-1 / s) : ℝ) := by
        simp only [Φ']
        rw [invert_ofReal, Complex.ofReal_mul, Complex.real_smul]
      rw [hΘ.range_frame h5.le, h6]
      by_cases h7 : c s * (-1 / s) = 0
      · rw [h7, Complex.ofReal_zero, h3]
      · refine (h2 _ h7 ?_).symm
        rw [abs_mul, abs_of_nonneg (hc0 _), abs_div, abs_neg, abs_one, one_div]
        exact (mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one _)).trans
          (inv_anti₀ (by positivity) h5.le)
  · rintro (_ | i)
    · exact contDiffOn_const
    · exact ((h.contDiffOn_term none).comp (contDiff_flipAngle true).contDiffOn
        (mapsTo_flipAngle _)).const_smul (flipSign true 1)
  · obtain ⟨G, hG, hGb, hGd⟩ := h.limit_top
    refine ⟨fun θ => G (flipAngle true θ), hG.comp (contDiff_flipAngle _).contDiffOn
      (mapsTo_flipAngle _), fun θ hθ => hGb _ (mapsTo_flipAngle _ hθ),
      ((isStripChange_flipStrip (-1) true).isExpDecaying_comp_sub (.inr rfl)
        (f := fun w => Φ (Complex.exp w)) (R := 0) (by rwa [hσ]) ((hΦ.comp
          Complex.contDiff_exp.contDiffOn fun w hw => mapsTo_exp_upperHalf hw).mono
            fun w hw => hw.1) hG).congr_of_lt (R := -Real.log ρ) fun w hw h => ?_⟩
    rw [exp_flipStrip, ← hnear (mapsTo_exp_upperHalf hw) (Complex.exp_ne_zero w)
      (norm_exp_lt hρ h), hp]
  · have h5 := contDiff_conj_exp.contDiffOn.smul ((contDiffOn_gauged hΦ hΦb hC).comp
      Complex.contDiff_exp.contDiffOn fun w hw => mapsTo_exp_upperHalf hw)
    have h6 := (isStripChange_flipStrip (-1) true).isExpDecaying_comp_sub (.inr rfl)
      (f := fun w => (starRingEnd ℂ) (Complex.exp w) •
        gaugePotential Φ C'.potential (Complex.exp w)) (R := 0) (by rw [hσ]; exact h.term_top)
      (h5.mono fun w hw => hw.1) (h.contDiffOn_term none)
    refine (h6.const_smul (R := 0) (((h5.comp (contDiff_flipStrip true).contDiffOn fun w hw =>
      flipStrip_mem true hw).sub ((h.contDiffOn_term none).comp ((contDiff_flipAngle true).comp
        Complex.imCLM.contDiff).contDiffOn fun w hw => mapsTo_flipAngle true hw)).mono
          fun w hw => hw.1) (flipSign true 1)).congr_of_lt (R := -Real.log ρ) fun w hw h => ?_
    have h7 : (starRingEnd ℂ) (Complex.exp w) * ((starRingEnd ℂ) (Complex.exp w) ^ 2)⁻¹ =
        -(starRingEnd ℂ) (invert (Complex.exp w)) := by
      have := (map_ne_zero (starRingEnd ℂ)).2 (Complex.exp_ne_zero w)
      simp only [invert, map_div₀, map_neg, map_one]
      field_simp
    rw [hp, h4 (mapsTo_exp_upperHalf hw) (Complex.exp_ne_zero w) (norm_exp_lt hρ h), invertForm,
      smul_smul, h7]
    refine ContinuousLinearMap.ext fun v => ?_
    change -(starRingEnd ℂ) (invert (Complex.exp w)) •
        gaugePotential Φ C'.potential (invert (Complex.exp w)) v -
          (-1 : ℝ) • T none (flipAngle true w.im) v =
      (-1 : ℝ) • ((starRingEnd ℂ) (Complex.exp (flipStrip true w)) •
        gaugePotential Φ C'.potential (Complex.exp (flipStrip true w)) v -
          T none (flipAngle true w.im) v)
    rw [exp_flipStrip, neg_smul, smul_sub, neg_one_smul, neg_one_smul]
  · let L : (Vec →L[ℝ] Vec) →L[ℝ] Vec →L[ℝ] Vec :=
      (ContinuousLinearMap.compL ℝ Vec Vec Vec ((H 0).inverse.restrictScalars ℝ)).comp
        ((ContinuousLinearMap.compL ℝ Vec Vec Vec).flip ((H 0).restrictScalars ℝ))
    have key {a : ℂ} {B B' S : Vec →L[ℝ] Vec} (h : a • B' = S) :
        a • ((H 0).inverse.restrictScalars ℝ).comp (B.comp ((H 0).restrictScalars ℝ)) -
          ((H 0).inverse.restrictScalars ℝ).comp (S.comp ((H 0).restrictScalars ℝ)) =
            L (a • (B - B')) := by
      subst h
      refine ContinuousLinearMap.ext fun v => ?_
      change a • (H 0).inverse (B (H 0 v)) - (H 0).inverse (a • B' (H 0 v)) =
        (H 0).inverse (a • (B (H 0 v) - B' (H 0 v)))
      rw [smul_sub, map_sub, map_smul, map_smul]
    refine ((isEndBounded_const 1 L).clm_apply (.inl rfl)
      (hΘ.isExpDecaying_potential (r := r) (R := R) hC hρ) (R := 0)
        ((hΘ.contDiffOn_sub hC hρ).mono fun w hw => hw.1)).congr_of_lt (R := 4 * ρ)
          fun w hw h => ?_
    obtain ⟨h5, h6⟩ := exp_mem_far hw h
    have h7 : Φ' =ᶠ[𝓝[upperHalf] Complex.exp w] fun _ => H 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const continuous_norm).mem_nhds h6)] with z hz
      exact hfar (le_of_lt hz)
    rw [gaugePotential_of_eventuallyEq' h5 h7, gaugePotential_const]
    exact key (conj_smul_gaugePotential_pointFrame (R := 2 * ρ) (by positivity) h5 (by linarith))

end IsFarFrame

/-- **The index** of an operator turned about. -/
theorem IsCap.hasIndex_turned (h : C'.IsCap r) (hR : C'.IsStatic R) (hρ : 1 ≤ ρ)
    (hΘ : C'.IsFarFrame ρ Θ) : (C'.turned r R ρ Θ).HasIndex C'.index := by
  have hρ' : 0 < ρ := by linarith
  have hC : ContDiffOn ℝ ∞ C'.potential upperHalf := h.isFramed.2.2.1
  obtain ⟨-, -, Φ, T, n, hΦ, hT, hn⟩ := h.hasIndex
  obtain ⟨Φ', A, hA, hAr, hΦ'⟩ := hΘ.exists_isGaugedBy (R := R) hρ' hΦ
  refine ⟨hΘ.hasRadial hC hρ', fun j => ?_, Φ', _, fun e => e.elim 3 fun _ => 4 - n none, hΦ', ?_,
    ?_⟩
  · obtain ⟨η, hη, h0⟩ := h.exists_invertForm_eq_zero hR
    refine mem_discTargets_of_eq_zero (fun z hz => ?_) ?_ (fun i => ?_) ?_
    · rcases eq_or_ne z 0 with rfl | hz0
      · exact h0 0 (.inr (by simpa using hη.le))
      · refine smul_eq_zero_of_right _ (if_neg fun h => hz (puncturedHalf_turned.ge ⟨?_, hz0⟩))
        rw [← invert_invert hz0]
        exact invert_mem_upperHalf h.1
    · rw [puncturedHalf_turned]
      exact fun z hz => (contDiffWithinAt_invertForm (puncturedHalf_elim0 ▸ contDiffOn_dbarOperator
        (puncturedHalf_elim0 ▸ hC) (contDiff_neckVariation hR.1).contDiffOn) hz.1 hz.2).mono
          sdiff_subset
    · filter_upwards [Metric.ball_mem_nhds _ hη] with z hz _
      exact h0 z (.inr (by simpa [turned] using (mem_ball_iff_norm.1 hz).le))
    · filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop η⁻¹] with z hz _
      exact h0 z (.inl ((inv_le_iff_one_le_mul₀' hη).1 hz))
  · rintro (_ | i)
    exacts [isSlowEnd_half_conj hA hAr, (hT none).flip true]
  · have h1 : n none - ∑ i : Fin 0, n (some i) + (0 : ℕ) = C'.index := hn
    change (3 : ℤ) - ∑ _ : Fin 1, (4 - n none) + (1 : ℕ) = C'.index
    simp at h1 ⊢
    linarith

end EndOperator

end KnotContact

end
