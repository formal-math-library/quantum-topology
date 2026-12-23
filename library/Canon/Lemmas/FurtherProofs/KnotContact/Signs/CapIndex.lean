/-
The index of problems over a cap.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Bridge
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Images
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.TurnedEnd
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ChangeHomotopy
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FrameSections
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Star

/-!
# The index of problems over a cap

A problem over a cap has its boundary condition up to a loop of changes of frame, which extends to
the half plane up to a turn of one coordinate.  So the problem has an index, and the turn is the
difference to that of the cap.

## Main results

* `KnotContact.EndOperator.IsCap.exists_hasIndex`: the index of problems over a cap.
* `KnotContact.EndOperator.IsCap.exists_isGauge_iff`: the number of equations tells whether the
  boundary conditions are the same up to a change of frame.
-/

open Set Filter Topology
open scoped ContDiff
open FloerAnalysis (CR.realSubspace)

noncomputable section

namespace KnotContact

/-- The argument of an exponential is the height in the strip. -/
theorem arg_exp_of_mem {w : ℂ} (hw : w ∈ endStrip) : (Complex.exp w).arg = w.im := by
  rw [← halfLog_im (by simpa using add_exp_mem hw 0) (Complex.exp_ne_zero w), halfLog_exp hw.1 hw.2]

/-- The term of order zero at a point depends only on the change of frame near it. -/
theorem gaugePotential_of_eventuallyEq' {Φ Ψ : ℂ → Vec →L[ℂ] Vec} {B : ℂ → Vec →L[ℝ] Vec} {z : ℂ}
    (hz : z ∈ upperHalf) (h : Φ =ᶠ[𝓝[upperHalf] z] Ψ) :
    gaugePotential Φ B z = gaugePotential Ψ B z := by
  have h1 := h.self_of_nhdsWithin hz
  have h2 : (fun w => (Φ w).restrictScalars ℝ) =ᶠ[𝓝[upperHalf] z]
      fun w => (Ψ w).restrictScalars ℝ := h.fun_comp (ContinuousLinearMap.restrictScalars ℝ)
  rw [gaugePotential, gaugePotential, h2.fderivWithin_eq (by rw [h1]), h1]

/-- Points far out in the strip are far out in the half plane. -/
theorem exp_mem_far {w : ℂ} (hw : w ∈ endStrip) {R : ℝ} (h : R < 1 * w.re) :
    Complex.exp w ∈ upperHalf ∧ R < ‖Complex.exp w‖ := by
  refine ⟨by simpa using add_exp_mem hw 0, ?_⟩
  rw [Complex.norm_exp]
  linarith [Real.add_one_le_exp w.re]

/-- The radial section of an operator, cut off far out, is one of every problem that is the operator
far out. -/
theorem DiscProblem.HasRadial.of_top {P : DiscProblem} {top : EndOperator} {R : ℝ}
    (h : (top.toProblem.problem P.radial).HasRadial)
    (hB : ContDiffOn ℝ ∞ P.potential (puncturedHalf P.puncture)) (hx : ∀ i, |P.puncture i| < R)
    (hR : ∀ s : ℝ, R ≤ |s| → P.frame s = top.frame s)
    (hR' : ∀ z ∈ upperHalf, R ≤ ‖z‖ → P.potential z = top.potential z) : P.HasRadial := by
  obtain ⟨h0, η, hη, hd, ht⟩ := h
  let χ (z : ℂ) : ℝ := Real.smoothTransition (‖z‖ ^ 2 - R ^ 2)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)
  have hχ1 {z : ℂ} (hz : |R| + 1 ≤ ‖z‖) : χ z = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith [abs_nonneg R, sq_abs R])
  have hχ0 {z : ℂ} (hz : ‖z‖ ≤ R) : χ z • η z = 0 := by
    rw [show χ z = 0 from Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg z]),
      zero_smul]
  have hs : ContDiffOn ℝ ∞ (fun z => χ z • η z) (puncturedHalf P.puncture) :=
    hχ.contDiffOn.smul (hη.2.1.mono fun z hz => ⟨hz.1, fun i => i.elim0⟩)
  have h1 : IsExpDecaying 1 fun w => χ (Complex.exp w) • η (Complex.exp w) - P.radial :=
    ht.congr_of_lt (R := |R| + 1) fun w hw h => by
      rw [hχ1 (exp_mem_far hw h).2.le, one_smul]
      rfl
  have hpt (i) (w : ℂ) (hw : -Real.log (R - |P.puncture i|) < -1 * w.re) :
      ‖P.puncture i + Complex.exp w‖ < R := by
    have h2 := norm_add_le (P.puncture i : ℂ) (Complex.exp w)
    have h3 : Real.exp w.re < R - |P.puncture i| :=
      (Real.lt_log_iff_exp_lt (sub_pos.2 (hx i))).1 (by linarith)
    rw [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs] at h2
    linarith
  refine ⟨h0, fun z => χ z • η z, ⟨fun z hz => ?_, hs, fun s hs => ?_, fun i => ?_, 1, ?_⟩,
    ⟨fun z hz => if_neg hz, contDiffOn_dbarOperator hB hs, fun i => ?_,
      hd.2.2.2.congr_of_lt (R := |R| + 1) fun w hw h => ?_⟩, h1⟩
  · by_cases h : z ∈ upperHalf
    · obtain ⟨i, rfl⟩ : ∃ i, z = P.puncture i := by
        by_contra h2
        exact hz ⟨h, fun i hi => h2 ⟨i, hi⟩⟩
      exact hχ0 (by simpa using (hx i).le)
    · exact (congrArg (χ z • ·) (hη.1 z fun h2 => h h2.1)).trans (smul_zero _)
  · obtain h | h := le_total R |s|
    · obtain ⟨v, hv⟩ := hη.2.2.1 s fun i => i.elim0
      exact ⟨χ s • v, by
        rw [hR s h, map_smul]
        exact congrArg _ hv⟩
    · exact ⟨0, (map_zero _).trans (hχ0 (by simpa using h)).symm⟩
  · exact (isExpDecaying_zero _).congr_of_lt fun w _ hw => hχ0 (hpt i w hw).le
  · change IsExpDecaying 1 fun w => χ (Complex.exp w) • η (Complex.exp w) - (1 : ℝ) • P.radial
    rwa [one_smul]
  · refine (isExpDecaying_zero _).congr_of_lt (R := -Real.log (R - |P.puncture i|))
      fun w _ hw => ?_
    have h2 : (fun z => χ z • η z) =ᶠ[𝓝 (P.puncture i + Complex.exp w)] 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (hpt i w hw)] with z hz
        using hχ0 (le_of_lt hz)
    exact (congrArg _ ((dbarOperator_congr h2).trans (congrFun dbarOperator_zero _))).trans
      (smul_zero _)
  · obtain ⟨hz, h2⟩ := exp_mem_far hw h
    have h3 : (fun z => χ z • η z) =ᶠ[𝓝 (Complex.exp w)] η := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h2] with z hz'
      rw [hχ1 (le_of_lt hz'), one_smul]
    have h4 : P.potential (Complex.exp w) = top.potential (Complex.exp w) :=
      hR' _ hz (by linarith [le_abs_self R])
    refine congrArg ((starRingEnd ℂ) (Complex.exp w) • ·) ((dbarOperator_congr h3).trans ?_)
    have h5 : Complex.exp w ∈ puncturedHalf P.puncture := ⟨hz, fun i hi => by
      rw [hi, Complex.norm_real, Real.norm_eq_abs] at h2
      linarith [hx i, le_abs_self R]⟩
    change _ = dbarOperator Fin.elim0 top.potential η _
    rw [dbarOperator, dbarOperator, if_pos h5, if_pos ⟨hz, fun i => i.elim0⟩, h4]

namespace EndProblem.IsOver

variable {E : EndProblem} {top : EndOperator} {r : Vec} {Φ N : ℂ → Vec →L[ℂ] Vec}
  {H : ℝ → Vec →L[ℂ] Vec} {T : Option (Fin 0) → ℝ → Vec →L[ℝ] Vec}

/-- A problem over `top` in the frame of `top`, followed by one that far out is constant along the
rays. -/
theorem isGaugedBy (hE : E.IsOver top) (hΦ : (top.toProblem.problem r).IsGaugedBy Φ T)
    {M : ℝ → Vec →L[ℂ] Vec} (hM : ∀ s v, E.frame s v = M s (top.frame s v))
    (hN : ContDiffOn ℝ ∞ N upperHalf) (hb : ∀ z ∈ upperHalf, Function.Bijective (N z))
    (hNM : ∀ (s : ℝ) v, Φ s (N s v) = M s (Φ s v)) (hH : IsFrameLoop H) {R : ℝ}
    (hR : ∀ z ∈ upperHalf, R ≤ ‖z‖ → N z = H z.arg) :
    (E.problem r).IsGaugedBy (fun z => (Φ z).comp (N z)) fun _ => framedTerm H (T none) := by
  have hΦs : ContDiffOn ℝ ∞ Φ upperHalf := puncturedHalf_elim0 ▸ hΦ.contDiffOn
  refine {
  injective_puncture := fun i => i.elim0
  contDiffOn_potential := puncturedHalf_elim0 ▸ hE.contDiffOn_potential
  contDiffOn := contDiffOn_comp hΦ.contDiffOn (puncturedHalf_elim0 ▸ hN)
  bijective := fun z hz => (hΦ.bijective z hz).comp (hb z hz.1)
  range_frame := fun s hs => by
    have h1 : range (top.frame s) = Φ s '' CR.realSubspace 3 := hΦ.range_frame s hs
    have h2 : ⇑(E.frame s) = M s ∘ top.frame s := funext (hM s)
    change range (E.frame s) = (fun v => Φ s (N s v)) '' CR.realSubspace 3
    rw [h2, range_comp, h1, image_image]
    exact image_congr fun v _ => (hNM s v).symm
  contDiffOn_term := fun _ => hH.contDiffOn_framedTerm contDiffOn_id (hΦ.contDiffOn_term none)
  limit := fun i => i.elim0
  limit_top := ?_
  term := fun i => i.elim0
  term_top := ?_ }
  · obtain ⟨G, hG, hGb, hd⟩ := hΦ.limit_top
    obtain ⟨R', hR'⟩ := exists_contDiffOn_top hΦ.contDiffOn
    refine ⟨fun θ => (G θ).comp (H θ), contDiffOn_comp hG hH.contDiff.contDiffOn, fun θ hθ =>
      (hGb θ hθ).comp (hH.bijective θ), ?_⟩
    have h1 := hd.comp_sub (.inl rfl) (hR'.sub (hG.comp Complex.imCLM.contDiff.contDiffOn
      fun w hw => hw.1)) (G := fun x => x.2.comp (H x.1)) isOpen_univ
      (contDiffOn_comp contDiffOn_snd (hH.contDiff.comp contDiff_fst).contDiffOn) fun _ _ => trivial
    refine h1.congr_of_lt (R := R) fun w hw h => ?_
    rw [hR _ (exp_mem_far hw h).1 (exp_mem_far hw h).2.le, arg_exp_of_mem hw]
    exact ContinuousLinearMap.ext fun v => by simp
  · obtain ⟨R', -, hR'⟩ := hE.eq_top
    have hB : ContDiffOn ℝ ∞ (gaugePotential Φ top.potential)
        (puncturedHalf (Fin.elim0 : Fin 0 → ℝ)) :=
      puncturedHalf_elim0 ▸ (contDiffOn_gaugePotential (Φ := fun _ => Φ)
        (B := fun _ => top.potential) (hΦs.comp contDiffOn_snd fun _ h => h.2)
        (fun _ z hz => hΦ.bijective z (puncturedHalf_elim0.ge hz))
        ((puncturedHalf_elim0 ▸ hΦ.contDiffOn_potential).comp contDiffOn_snd fun _ h => h.2)).comp
          (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id).contDiffOn fun z hz => ⟨trivial, hz⟩
    obtain ⟨R'', hR''⟩ := exists_contDiffOn_top hB
    have hr {K : ℝ → Vec →L[ℂ] Vec} (hK : ContDiff ℝ ∞ K) : ContDiffOn ℝ ∞
        (fun x : ℝ × (Vec →L[ℝ] Vec) => (K x.1).restrictScalars ℝ) univ :=
      ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp
        (hK.comp contDiff_fst)).contDiffOn
    have h1 := hΦ.term_top.comp_sub (.inl rfl)
      ((contDiff_conj_exp.contDiffOn.smul hR'').sub ((hΦ.contDiffOn_term none).comp
        Complex.imCLM.contDiff.contDiffOn fun w hw => hw.1))
      (G := fun x => ((H x.1).inverse.restrictScalars ℝ).comp
        (x.2.comp ((H x.1).restrictScalars ℝ)))
      isOpen_univ ((hr hH.inverse.contDiff).clm_comp (contDiffOn_snd.clm_comp (hr hH.contDiff)))
      fun _ _ => trivial
    refine h1.congr_of_lt (R := max R R') fun w hw h => ?_
    obtain ⟨hz, h2⟩ := exp_mem_far hw h
    have h3 : N =ᶠ[𝓝[upperHalf] Complex.exp w] fun z => H z.arg := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
        continuous_norm).mem_nhds ((le_max_left _ _).trans_lt h2))] with z hz hz'
      exact hR z hz (le_of_lt hz')
    have h4 : gaugePotential Φ E.potential (Complex.exp w) =
        gaugePotential Φ top.potential (Complex.exp w) := by
      rw [gaugePotential, gaugePotential, hR' _ hz ((le_max_right _ _).trans h2.le)]
    change (starRingEnd ℂ) (Complex.exp w) • gaugePotential (fun z => (Φ z).comp (N z)) E.potential
      (Complex.exp w) - framedTerm H (T none) w.im = _
    rw [gaugePotential_comp _ hΦs hN hz (hΦ.bijective _ (puncturedHalf_elim0.ge hz)),
      gaugePotential_of_eventuallyEq' hz h3, conj_smul_gaugePotential hH.contDiff hz
        (Complex.exp_ne_zero w), arg_exp_of_mem hw, framedTerm_sub, h4]
    exact ContinuousLinearMap.ext fun v => by simp [EndProblem.problem, EndOperator.toProblem]

/-- The radial section of `top`, cut off far out, is one of a problem over it. -/
theorem hasRadial (hE : E.IsOver top) (h : (top.toProblem.problem r).HasRadial) :
    (E.problem r).HasRadial := by
  obtain ⟨R, hR, hR'⟩ := hE.eq_top
  exact .of_top h (puncturedHalf_elim0 ▸ hE.contDiffOn_potential) (fun i => i.elim0) hR hR'

end EndProblem.IsOver

/-- Two totally real frames differ by complex linear maps. -/
theorem exists_frameMap {F F' : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} (hF : ContDiff ℝ ∞ F)
    (hF' : ContDiff ℝ ∞ F') (hr : ∀ s, LinearIndependent ℂ fun i => F s (Pi.single i 1))
    (hr' : ∀ s, LinearIndependent ℂ fun i => F' s (Pi.single i 1)) :
    ∃ M : ℝ → Vec →L[ℂ] Vec, ContDiff ℝ ∞ M ∧ (∀ s, Function.Bijective (M s)) ∧
      (∀ s v, F' s v = M s (F s v)) ∧ ∀ s, F' s = F s → M s = .id ℂ Vec := by
  let G (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (s : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
    .of fun i j => F s (Pi.single j 1) i
  have hG {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec}
      (hr : ∀ s, LinearIndependent ℂ fun i => F s (Pi.single i 1)) (s : ℝ) : IsUnit (G F s).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 (hr s))
  have hGF (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (s : ℝ) (v : Fin 3 → ℝ) :
      F s v = (G F s).mulVec fun i => (v i : ℂ) := by
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
    funext i
    simp [Matrix.mulVec, dotProduct, G, mul_comm]
  have hGs {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} (hF : ContDiff ℝ ∞ F) (i j : Fin 3) :
      ContDiff ℝ ∞ fun s => G F s i j := contDiff_pi.1 (hF.clm_apply contDiff_const) i
  refine ⟨fun s => matrixMap (G F' s * (G F s)⁻¹), contDiff_matrixMap fun i j => ?_, fun s =>
    bijective_matrixMap ?_, fun s v => ?_, fun s hs => ?_⟩
  · simp only [Matrix.mul_apply]
    exact ContDiff.sum fun k _ => (hGs hF' i k).mul (FloerAnalysis.CR.contDiff_matrix_inv (hGs hF)
      (fun s => (hG hr s).ne_zero) k j)
  · rw [Matrix.det_mul]
    exact mul_ne_zero (hG hr' s).ne_zero (Matrix.det_ne_zero_of_right_inverse
      (Matrix.nonsing_inv_mul _ (hG hr s)))
  · rw [matrixMap_apply, hGF F, hGF F', Matrix.mulVec_mulVec, mul_assoc,
      Matrix.nonsing_inv_mul _ (hG hr s), mul_one]
  · have h : G F' s = G F s := by simp only [G, hs]
    beta_reduce
    rw [h, Matrix.mul_nonsing_inv _ (hG hr s), matrixMap_one]

/-- A problem over a gauged one is gauged, up to a turn of one coordinate, which is none exactly
when the boundary conditions are the same up to a change of frame. -/
theorem EndProblem.IsOver.exists_headTurn {E : EndProblem} {top : EndOperator} {r : Vec}
    {Φ : ℂ → Vec →L[ℂ] Vec} {T : Option (Fin 0) → ℝ → Vec →L[ℝ] Vec} (hE : E.IsOver top)
    (htop : top.IsFramed r) (hΦ : (top.toProblem.problem r).IsGaugedBy Φ T) :
    ∃ k : ℤ, ((∃ Ψ, E.IsGauge top Ψ) ↔ k = 0) ∧
      ∃ Φ', (E.problem r).IsGaugedBy Φ' fun _ => framedTerm (headTurn k) (T none) := by
  have hreal (s : ℝ) : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
  have hs : ContDiffOn ℝ ∞ Φ upperHalf := puncturedHalf_elim0 ▸ hΦ.contDiffOn
  have hb (z) (hz : z ∈ upperHalf) : Function.Bijective (Φ z) :=
    hΦ.bijective z (puncturedHalf_elim0.ge hz)
  have hi {z : ℂ} (hz : z ∈ upperHalf) := isInvertible_of_bijective (hb z hz)
  have hs' := contDiffOn_frame_inverse hs hb
  have h0 (θ : ℝ) : headTurn 0 θ = .id ℂ Vec :=
    ContinuousLinearMap.ext fun v => funext fun i => by simp [headTurn_apply]
  by_cases hg : ∃ Ψ, E.IsGauge top Ψ
  · obtain ⟨Ψ, hΨ, hΨb, ⟨R, hR⟩, hF⟩ := hg
    refine ⟨0, iff_of_true ⟨Ψ, hΨ, hΨb, ⟨R, hR⟩, hF⟩ rfl, _, hE.isGaugedBy hΦ
      (N := fun z => (Φ z).inverse.comp ((Ψ z).comp (Φ z))) (M := fun s => Ψ s) hF
      (contDiffOn_comp hs' (contDiffOn_comp hΨ hs)) (fun z hz => ?_) (fun s v => ?_)
      (isFrameLoop_headTurn 0) (R := R) fun z hz hzR => ?_⟩
    · exact (hi hz).inverse.bijective.comp ((hΨb z hz).comp (hb z hz))
    · exact (hi (hreal s)).self_apply_inverse _
    · rw [hR z hz hzR, h0]
      exact ContinuousLinearMap.ext fun v => (hi hz).inverse_apply_self v
  · obtain ⟨M, hM, hMb, hMF, hM1⟩ :=
      exists_frameMap htop.1 hE.contDiff_frame htop.2.1 hE.totallyReal
    obtain ⟨R, hR, -⟩ := hE.eq_top
    have hc {Ψ : ℂ → Vec →L[ℂ] Vec} (hΨ : ContDiffOn ℝ ∞ Ψ upperHalf) :
        ContDiffOn ℝ ∞ (fun s : ℝ => Ψ s) univ :=
      (hΨ.comp_contDiff Complex.ofRealCLM.contDiff hreal).contDiffOn
    obtain ⟨k, N, hN, hNb, hNL, R', hR'⟩ := exists_filling
      (L := fun s => (Φ s).inverse.comp ((M s).comp (Φ s)))
      (contDiffOn_univ.1 (contDiffOn_comp (hc hs') (contDiffOn_comp hM.contDiffOn (hc hs))))
      (fun s => (hi (hreal s)).inverse.bijective.comp ((hMb s).comp (hb s (hreal s)))) (R := R)
      fun s hs => by
        rw [hM1 s (hR s hs)]
        exact ContinuousLinearMap.ext fun v => (hi (hreal s)).inverse_apply_self v
    have hNM (s : ℝ) (v : Vec) : Φ s (N s v) = M s (Φ s v) := by
      rw [hNL]
      exact (hi (hreal s)).self_apply_inverse _
    refine ⟨k, ⟨fun h => (hg h).elim, ?_⟩, _,
      hE.isGaugedBy hΦ hMF hN hNb hNM (isFrameLoop_headTurn k) hR'⟩
    rintro rfl
    refine ⟨fun z => (Φ z).comp ((N z).comp (Φ z).inverse),
      contDiffOn_comp hs (contDiffOn_comp hN hs'), fun z hz => (hb z hz).comp ((hNb z hz).comp
        (hi hz).inverse.bijective), ⟨R', fun z hz hzR => ?_⟩, fun s v => ?_⟩
    · beta_reduce
      rw [hR' z hz hzR, h0]
      exact ContinuousLinearMap.ext fun v => (hi hz).self_apply_inverse v
    · rw [hMF]
      exact (congrArg (M s) ((hi (hreal s)).self_apply_inverse _)).symm.trans (hNM s _).symm

namespace EndOperator.IsCap

variable {top : EndOperator} {r : Vec} {E : EndProblem}

/-- Problems over a cap are gauged, and their ends are invertible after the same shifts. -/
theorem exists_isGaugedBy (h : top.IsCap r) : ∃ δ₀ > 0, ∀ E : EndProblem, E.IsOver top →
    ∃ Φ T, (E.problem r).IsGaugedBy Φ T ∧ ∀ s ∈ Ioo (0 : ℝ) δ₀,
      ScaledHalfPlane.IsInvertibleEnd fun θ => T none θ + s • .id ℝ Vec := by
  obtain ⟨-, -, Φ, T, n, hΦ, hn, -⟩ := h.hasIndex
  obtain ⟨δ, hδ, hs⟩ := hn none
  refine ⟨δ, hδ, fun E hE => ?_⟩
  obtain ⟨k, -, Φ', hΦ'⟩ := hE.exists_headTurn h.isFramed hΦ
  exact ⟨Φ', _, hΦ', fun s hsδ => (endIndex_headTurn_add k (hs s hsδ).1).1⟩

/-- **Problems over a cap** have an index, and it is that of the cap exactly when the boundary
conditions are the same up to a change of frame. -/
theorem exists_hasIndex (h : top.IsCap r) (hE : E.IsOver top)
    (hi : ∀ j, E.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) :
    ∃ k : ℤ, (E.problem r).HasIndex k ∧
      ((∃ Φ, E.IsGauge top Φ) ↔ k = top.index + E.unknowns) := by
  obtain ⟨hr, -, Φ, T, n, hΦ, hn, hk⟩ := h.hasIndex
  obtain ⟨k, hg, Φ', hΦ'⟩ := hE.exists_headTurn h.isFramed hΦ
  have hk' : n none = top.index := by
    change n none - ∑ i : Fin 0, n (some i) + ((0 : ℕ) : ℤ) = _ at hk
    simpa using hk
  refine ⟨n none + 2 * k + E.unknowns, ⟨hE.hasRadial hr, hi, Φ', _, fun _ => n none + 2 * k, hΦ',
    fun _ => (hn none).headTurn k, ?_⟩, hg.trans ?_⟩
  · change n none + 2 * k - ∑ i : Fin 0, (n none + 2 * k) + (E.unknowns : ℤ) = _
    simp
  · omega

/-- A framed problem has the boundary condition of the cap, up to a change of frame, if its numbers
of unknowns and equations fit. -/
theorem exists_isGauge_iff (h : top.IsCap r) (hE : E.IsOver top) (hf : E.IsFramed r) :
    (∃ Φ, E.IsGauge top Φ) ↔ E.equations = E.unknowns + top.index := by
  obtain ⟨k, hk, hg⟩ := h.exists_hasIndex hE hf.1
  have h1 : (E.equations : ℤ) = k := hk.eq_of_isFramedBy (Q := E.form) hf
  exact hg.trans (by lia)

end EndOperator.IsCap

end KnotContact

end
