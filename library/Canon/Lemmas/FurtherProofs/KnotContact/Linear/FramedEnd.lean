/-
The ends of Cauchy-Riemann problems in a frame that turns along the end.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FrameFamily
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Excision
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.MultiplierEquiv

/-!
# Ends in a frame that turns

A loop of invertible complex linear maps is a change of frame of the half plane without the origin,
constant along the rays.  It carries invertible ends to invertible ones, and it changes all indices
by the same number.

## Main definitions

* `KnotContact.IsFrameLoop H`: loops of frames at the identity.
* `KnotContact.framedTerm H T`: the term of an end in these frames.

## Main results

* `KnotContact.conj_smul_gaugePotential`: the term of order zero in these frames.
* `KnotContact.IsFrameLoop.exists_endIndex`: the index of an end in these frames.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open ScaledHalfPlane

/-- A smooth loop of invertible complex linear maps at the identity. -/
structure IsFrameLoop (H : ℝ → Vec →L[ℂ] Vec) : Prop where
  contDiff : ContDiff ℝ ∞ H
  bijective : ∀ θ, Function.Bijective (H θ)
  apply_zero : H 0 = .id ℂ Vec
  apply_pi : H Real.pi = .id ℂ Vec

/-- The term of an end in the frames `H θ`. -/
def framedTerm (H : ℝ → Vec →L[ℂ] Vec) (T : ℝ → Vec →L[ℝ] Vec) (θ : ℝ) : Vec →L[ℝ] Vec :=
  ((H θ).inverse.restrictScalars ℝ).comp
    (Complex.I • (deriv H θ).restrictScalars ℝ + (T θ).comp ((H θ).restrictScalars ℝ))

/-- On the half plane the logarithm has the argument as its imaginary part. -/
theorem halfLog_im {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0) : (halfLog z).im = z.arg := by
  have h := halfLog_exp (w := Complex.log z) (by
    rw [Complex.log_im]
    exact Complex.arg_nonneg_iff.2 hz) (by
    rw [Complex.log_im]
    exact Complex.arg_le_pi z)
  rw [Complex.exp_log h0] at h
  rw [h, Complex.log_im]

/-- The derivative of the argument on the half plane. -/
theorem hasFDerivWithinAt_arg {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0) :
    HasFDerivWithinAt Complex.arg (Complex.imCLM.comp
      ((ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ)) upperHalf z := by
  refine (Complex.imCLM.hasFDerivAt.comp z ((hasDerivAt_halfLog hz
    h0).hasFDerivAt.restrictScalars ℝ)).hasFDerivWithinAt.congr_of_eventuallyEq ?_
    (halfLog_im hz h0).symm
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (isOpen_compl_singleton.mem_nhds h0)] with w hw hw0 using (halfLog_im hw hw0).symm

/-- The argument is smooth on the half plane without the origin. -/
theorem contDiffOn_arg : ContDiffOn ℝ ∞ Complex.arg (upperHalf \ {0}) := fun z hz =>
  (Complex.imCLM.contDiff.contDiffAt.comp z
    ((((analyticAt_clog (mem_slitPlane hz.1 hz.2)).contDiffAt.comp z
      (contDiffAt_const.mul contDiffAt_id)).add contDiffAt_const).restrict_scalars
        ℝ)).contDiffWithinAt.congr (fun _ hw => (halfLog_im hw.1 hw.2).symm)
          (halfLog_im hz.1 hz.2).symm

variable {H : ℝ → Vec →L[ℂ] Vec} {S T : ℝ → Vec →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec} {z : ℂ}

/-- The derivative of a field of maps that is constant along the rays. -/
theorem hasFDerivWithinAt_frame (hH : ContDiff ℝ ∞ H) (hz : z ∈ upperHalf) (h0 : z ≠ 0) :
    HasFDerivWithinAt (fun w : ℂ => (H w.arg).restrictScalars ℝ) ((Complex.imCLM.comp
      ((ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ)).smulRight
        ((deriv H z.arg).restrictScalars ℝ)) upperHalf z := by
  have h1 := ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).hasFDerivAt.comp z.arg
    (hH.differentiable (by simp) z.arg).hasDerivAt.hasFDerivAt).comp_hasFDerivWithinAt z
      (hasFDerivWithinAt_arg hz h0)
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp

/-- **A frame that is constant along the rays** acts on terms of order zero as on those of ends. -/
theorem conj_smul_gaugePotential (hH : ContDiff ℝ ∞ H) (hz : z ∈ upperHalf) (h0 : z ≠ 0) :
    (starRingEnd ℂ) z • gaugePotential (fun w => H w.arg) B z =
      framedTerm H (fun _ => (starRingEnd ℂ) z • B z) z.arg := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : (starRingEnd ℂ) z * ((z⁻¹).im + Complex.I * (z⁻¹).re) = Complex.I := by
    have h2 : ((z⁻¹).im + Complex.I * (z⁻¹).re : ℂ) = Complex.I * (starRingEnd ℂ) z⁻¹ :=
      Complex.ext (by simp [neg_div]) (by simp)
    rw [h2, map_inv₀]
    field_simp [(map_ne_zero (starRingEnd ℂ)).2 h0]
  simp only [gaugePotential, framedTerm, (hasFDerivWithinAt_frame hH hz h0).fderivWithin
    (uniqueDiffWithinAt_upper hz)]
  simp [-Complex.inv_re, -Complex.inv_im, ← Complex.coe_smul]
  match_scalars
  linear_combination h1

/-- The term of an end in moving frames is as smooth as the term is. -/
theorem IsFrameLoop.contDiffOn_framedTerm (h : IsFrameLoop H) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {n : ℕ∞} {a : E → ℝ} {A : E → Vec →L[ℝ] Vec}
    (ha : ContDiffOn ℝ n a s) (hA : ContDiffOn ℝ n A s) :
    ContDiffOn ℝ n (fun x => framedTerm H (fun _ => A x) (a x)) s := by
  have hr : ∀ {Φ : ℝ → Vec →L[ℂ] Vec}, ContDiff ℝ ∞ Φ →
      ContDiffOn ℝ n (fun x => (Φ (a x)).restrictScalars ℝ) s := fun hΦ =>
    (((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp hΦ).of_le
      (by exact_mod_cast le_top)).comp_contDiffOn ha
  have hi : ContDiff ℝ ∞ fun θ => (H θ).inverse := contDiffOn_univ.1
    (contDiffOn_frame_inverse h.contDiff.contDiffOn fun θ _ => h.bijective θ)
  have hd : ContDiff ℝ ∞ (deriv H) := (contDiff_infty_iff_deriv.1 h.contDiff).2
  exact (hr hi).clm_comp (((hr hd).const_smul Complex.I).add (hA.clm_comp (hr h.contDiff)))

/-- Two terms in the same frames. -/
theorem framedTerm_sub (H : ℝ → Vec →L[ℂ] Vec) (S T : ℝ → Vec →L[ℝ] Vec) (θ : ℝ) :
    framedTerm H S θ - framedTerm H T θ =
      ((H θ).inverse.restrictScalars ℝ).comp ((S θ - T θ).comp ((H θ).restrictScalars ℝ)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [framedTerm]

/-- The inverse loop of frames. -/
theorem IsFrameLoop.inverse (h : IsFrameLoop H) : IsFrameLoop fun θ => (H θ).inverse where
  contDiff := contDiffOn_univ.1
    (contDiffOn_frame_inverse h.contDiff.contDiffOn fun θ _ => h.bijective θ)
  bijective θ := (isInvertible_of_bijective (h.bijective θ)).inverse.bijective
  apply_zero := by rw [h.apply_zero, ContinuousLinearMap.inverse_id]
  apply_pi := by rw [h.apply_pi, ContinuousLinearMap.inverse_id]

/-- The frames of a loop multiply sections. -/
theorem IsFrameLoop.exists_isMultiplier (h : IsFrameLoop H) :
    ∃ c, IsMultiplier {0} (fun _ => 1) (realBoundary 3) {0} (fun _ => 1) (realBoundary 3) c
      fun z => (H z.arg).restrictScalars ℝ := by
  have hr : Continuous fun A : Vec →L[ℂ] Vec => A.restrictScalars ℝ :=
    ContinuousLinearMap.continuous_restrictScalars ℝ
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := Real.pi)).exists_bound_of_continuousOn
    (hr.comp h.contDiff.continuous).continuousOn
  obtain ⟨C', hC'⟩ := (isCompact_Icc (a := 0) (b := Real.pi)).exists_bound_of_continuousOn
    (hr.comp (contDiff_infty_iff_deriv.1 h.contDiff).2.continuous).continuousOn
  refine ⟨max 1 (max C C'), le_max_left _ _, ?_, fun s hs x hx => ?_, fun z hz => ?_,
    fun z hz => ?_, fun z _ => .inr ?_⟩
  · exact ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp
      h.contDiff).comp_contDiffOn (by simpa using contDiffOn_arg)
  · have h1 : H (Complex.arg s) = .id ℂ Vec := by
      obtain h2 | h2 := le_or_gt 0 s
      · rw [Complex.arg_ofReal_of_nonneg h2, h.apply_zero]
      · rw [Complex.arg_ofReal_of_neg h2, h.apply_pi]
    simpa [h1] using hx
  · simpa using (hC _ (arg_mem_Icc hz.1)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have h0 : z ≠ 0 := by simpa using hz.2
    have h1 : scale {0} z = ‖z‖ := by simp [scale, density]
    have h2 : ‖Complex.imCLM.comp
        ((ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ)‖ ≤ ‖z‖⁻¹ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
        simpa [mul_comm] using Complex.abs_im_le_norm (v * z⁻¹)
    rw [(hasFDerivWithinAt_frame h.contDiff hz.1 h0).fderivWithin (uniqueDiffWithinAt_upper hz.1),
      ContinuousLinearMap.norm_smulRight_apply, h1, one_mul, mul_one]
    calc _ ≤ ‖z‖ * (‖z‖⁻¹ * C') := by
          gcongr
          exact hC' _ (arg_mem_Icc hz.1)
      _ = C' := mul_inv_cancel_left₀ (norm_ne_zero_iff.2 h0) C'
      _ ≤ _ := (le_max_right _ _).trans (le_max_right _ _)
  · exact ⟨le_mul_of_one_le_left (scale_nonneg _ _) (le_max_left _ _),
      le_mul_of_one_le_left (scale_nonneg _ _) (le_max_left _ _)⟩

/-- **Frames of an end** carry operators of the half plane without the origin to operators of the
same kernel and cokernel. -/
theorem IsFrameLoop.bijective_and_index_eq (h : IsFrameLoop H) {B B' : ℂ → Vec →L[ℝ] Vec}
    (hB : IsTerm {0} B) (hB' : IsTerm {0} B') (he : ∀ z ∈ upperHalf, z ≠ 0 →
      (starRingEnd ℂ) z • B' z = framedTerm H (fun _ => (starRingEnd ℂ) z • B z) z.arg) :
    (Function.Bijective (operator {0} (fun _ => 1) (realBoundary 3) B) →
      Function.Bijective (operator {0} (fun _ => 1) (realBoundary 3) B')) ∧
    ((operator {0} (fun _ => 1) (realBoundary 3) B).IsFredholm →
      (operator {0} (fun _ => 1) (realBoundary 3) B').toLinearMap.index =
        (operator {0} (fun _ => 1) (realBoundary 3) B).toLinearMap.index) := by
  obtain ⟨c, hc⟩ := h.exists_isMultiplier
  obtain ⟨c', hc'⟩ := h.inverse.exists_isMultiplier
  have hX : IsMarking {0} := isMarking_singleton (by simp)
  obtain ⟨M, N, -, -, hMN⟩ := exists_multiplierEquiv hX isWeight_one hc hc' fun z _ => by
    have hi := isInvertible_of_bijective (h.bijective z.arg)
    exact ⟨ContinuousLinearMap.ext fun v => hi.inverse_apply_self v,
      ContinuousLinearMap.ext fun v => hi.self_apply_inverse v⟩
  have h1 := hMN B' B (hB'.isBoundedField _) (hB.isBoundedField _) fun z hz v => by
    have h0 : z ≠ 0 := by simpa using hz.2
    have h2 : B' z = gaugePotential (fun w => H w.arg) B z :=
      smul_right_injective _ ((map_ne_zero (starRingEnd ℂ)).2 h0)
        ((he z hz.1 h0).trans (conj_smul_gaugePotential h.contDiff hz.1 h0).symm)
    refine ⟨(H z.arg).map_smul _ _, ?_⟩
    rw [h2]
    exact ((isInvertible_of_bijective (h.bijective z.arg)).self_apply_inverse _).symm
  refine ⟨fun hb => (N.bijective.of_comp_iff' _).1 ((funext h1 : _ ∘ M = N ∘ _) ▸
    hb.comp M.bijective), fun hf => ?_⟩
  refine (FloerAnalysis.isFredholm_index_eq_of_intertwine hf M.symm N.symm ?_).2
  convert isCompactOperator_zero
  refine sub_eq_zero.2 (funext fun ξ => N.eq_symm_apply.2 ?_)
  have h2 := h1 (M.symm ξ)
  rw [M.apply_symm_apply] at h2
  exact h2.symm

/-- The limit of a term of order zero in another frame. -/
theorem IsFrameLoop.tendsto (h : IsFrameLoop H) {l : Filter ℂ}
    (hl : ∀ᶠ z in l, z ∈ upperHalf ∧ z ≠ 0)
    (hB : Tendsto (fun z => (starRingEnd ℂ) z • B z - T z.arg) l (𝓝 0)) :
    Tendsto (fun z => (starRingEnd ℂ) z • gaugePotential (fun w => H w.arg) B z -
      framedTerm H T z.arg) l (𝓝 0) := by
  have hr : Continuous fun A : Vec →L[ℂ] Vec => A.restrictScalars ℝ :=
    ContinuousLinearMap.continuous_restrictScalars ℝ
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := Real.pi)).exists_bound_of_continuousOn
    (hr.comp h.contDiff.continuous).continuousOn
  obtain ⟨C', hC'⟩ := (isCompact_Icc (a := 0) (b := Real.pi)).exists_bound_of_continuousOn
    (hr.comp h.inverse.contDiff.continuous).continuousOn
  have h1 := (tendsto_norm_zero.comp hB).const_mul (C' * C)
  rw [mul_zero] at h1
  refine squeeze_zero_norm' (hl.mono fun z hz => ?_) h1
  rw [conj_smul_gaugePotential h.contDiff hz.1 hz.2, framedTerm_sub]
  calc _ ≤ ‖(H z.arg).inverse.restrictScalars ℝ‖ * (‖(starRingEnd ℂ) z • B z - T z.arg‖ *
        ‖(H z.arg).restrictScalars ℝ‖) := (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ C' * (‖(starRingEnd ℂ) z • B z - T z.arg‖ * C) := by
        have h2 := hC' _ (arg_mem_Icc hz.1)
        gcongr
        exacts [(norm_nonneg _).trans h2, h2, hC _ (arg_mem_Icc hz.1)]
    _ = C' * C * ‖(starRingEnd ℂ) z • B z - T z.arg‖ := by ring

/-- The limits of a term of order zero in another frame. -/
theorem IsFrameLoop.hasLimits (h : IsFrameLoop H) (hB : HasLimits {0} B (fun _ => S) T) :
    HasLimits {0} (gaugePotential (fun w => H w.arg) B) (fun _ => framedTerm H S)
      (framedTerm H T) := by
  have hc {T : ℝ → Vec →L[ℝ] Vec} (hT : ContinuousOn T (Icc 0 Real.pi)) :
      ContinuousOn (framedTerm H T) (Icc 0 Real.pi) :=
    contDiffOn_zero.1 (h.contDiffOn_framedTerm (n := 0) contDiffOn_id (contDiffOn_zero.2 hT))
  refine ⟨?_, fun a ha ha' => ⟨hc (hB.hasEnd a ha ha').1, ?_⟩, hc hB.hasTop.1, hasTop_iff.2 ?_⟩
  · have h0 : ∀ z ∈ upperHalf \ ({0} : Finset ℂ), z ∈ upperHalf ∧ z ≠ 0 := by simp
    refine ((Complex.continuous_conj.continuousOn.inv₀ fun z hz => by
      simpa using (h0 z hz).2).smul (contDiffOn_zero.1 (h.contDiffOn_framedTerm (n := 0)
        (contDiffOn_zero.2 (contDiffOn_arg.continuousOn.mono h0)) (contDiffOn_zero.2
          (Complex.continuous_conj.continuousOn.smul hB.continuousOn))))).congr fun z hz => ?_
    exact (inv_smul_smul₀ ((map_ne_zero (starRingEnd ℂ)).2 (h0 z hz).2) _).symm.trans
      (congrArg _ (conj_smul_gaugePotential h.contDiff (h0 z hz).1 (h0 z hz).2))
  · obtain rfl := Finset.mem_singleton.1 ha
    have h1 := hasEnd_iff.1 (hB.hasEnd 0 ha ha').2
    simp only [sub_zero] at h1
    refine hasEnd_iff.2 ?_
    simp only [sub_zero]
    exact h.tendsto (eventually_mem_nhdsWithin.mono fun z hz => ⟨hz.1, hz.2⟩) h1
  · refine h.tendsto ?_ (hasTop_iff.1 hB.hasTop.2)
    filter_upwards [mem_inf_of_left (hasBasis_cobounded_norm.mem_of_mem (i := 1) trivial),
      mem_inf_of_right (mem_principal_self _)] with z hz hz'
    exact ⟨hz', norm_pos_iff.1 (zero_lt_one.trans_le hz)⟩

/-- **The index of an end in other frames** differs by a number that depends on the frames alone. -/
theorem IsFrameLoop.exists_endIndex (h : IsFrameLoop H) (hS : IsInvertibleEnd S)
    (hT : IsInvertibleEnd T) : IsInvertibleEnd (framedTerm H T) ∧
      endIndex (framedTerm H T) - endIndex T = endIndex (framedTerm H S) - endIndex S := by
  have hX : IsMarking {0} := isMarking_singleton (by simp)
  have hi {T : ℝ → Vec →L[ℝ] Vec} (hT : IsInvertibleEnd T) : IsInvertibleEnd (framedTerm H T) := by
    have hc : ContinuousOn (framedTerm H T) (Icc 0 Real.pi) := contDiffOn_zero.1
      (h.contDiffOn_framedTerm (n := 0) contDiffOn_id (contDiffOn_zero.2 hT.1))
    have ht {T : ℝ → Vec →L[ℝ] Vec} (hT : ContinuousOn T (Icc 0 Real.pi)) :
        IsTerm {0} (endTerm T) := by
      simpa using (hasLimits_endTerm hT (a := 0) (by simp)).isTerm hX
    refine ⟨hc, (h.bijective_and_index_eq (ht hT.1) (ht hc) fun z hz h0 => ?_).1 hT.2⟩
    rw [conj_smul_endTerm h0, conj_smul_endTerm h0]
    rfl
  refine ⟨hi hT, ?_⟩
  obtain ⟨B, hB⟩ := exists_hasLimits (X := {0}) (T := fun _ => S) (T' := T) (fun _ _ _ => hS.1) hT.1
  have h1 := isFredholm_index hX hB (fun _ _ _ => hS) hT
  have h2 := isFredholm_index hX (h.hasLimits hB) (fun _ _ _ => hi hS) (hi hT)
  have h3 := (h.bijective_and_index_eq (hB.isTerm hX) ((h.hasLimits hB).isTerm hX)
    fun z hz h0 => conj_smul_gaugePotential h.contDiff hz h0).2 h1.1
  have hf : ({0} : Finset ℂ).filter (fun a => a.im = 0) = {0} := by simp [Finset.filter_singleton]
  rw [h1.2, h2.2, hf, Finset.sum_singleton, Finset.sum_singleton] at h3
  linarith

end KnotContact

end
