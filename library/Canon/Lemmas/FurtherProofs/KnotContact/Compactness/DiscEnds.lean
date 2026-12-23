/-
The discs of a cylindrical structure as curves with cylinders at their ends.
-/
import Canon.Lemmas.KnotContact.LinkStrip
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.AffineCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Chords
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.MaximumPrinciple
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SmoothLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Data
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Ends

/-!
# Discs with cylinders at their ends

At an end where a disc converges exponentially to the cylinder over a chord, the actions of its half
circles tend to the length of the chord.  So the discs of a cylindrical structure that is standard
far away are discs in the setting of compactness.

## Main results

* `KnotContact.Compactness.hasCylinderEnds_of_isDisc`
-/

open Set Filter Topology MeasureTheory Metric Bornology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness

variable {J : Phase → Phase →L[ℝ] Phase} {L : Set Phase} {R : ℝ} {T : Target}

/-- The end of the strip where `σ re w` is large. -/
def stripEnd (σ : ℝ) : Filter ℂ :=
  comap (fun w => σ * w.re) atTop ⊓ 𝓟 endStrip

theorem halfLog_eq_log {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0) : halfLog z = Complex.log z := by
  conv_lhs => rw [← Complex.exp_log h0]
  exact halfLog_exp (by rw [Complex.log_im]; exact Complex.arg_nonneg_iff.2 hz)
    (by rw [Complex.log_im]; exact Complex.arg_le_pi z)

private theorem log_mem_endStrip {z : ℂ} (hz : z ∈ upperHalf) : Complex.log z ∈ endStrip := by
  constructor <;> rw [Complex.log_im]
  exacts [Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi z]

theorem tendsto_log_infinity : Tendsto Complex.log (cobounded ℂ ⊓ 𝓟 upperHalf) (stripEnd 1) := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
  · have h := Real.tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop (E := ℂ))
    refine (h.mono_left inf_le_left).congr fun z => ?_
    simp [Complex.log_re]
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz using log_mem_endStrip hz

theorem tendsto_log_sub (a : ℝ) :
    Tendsto (fun z => Complex.log (z - a)) (𝓝[upperHalf \ {(a : ℂ)}] a) (stripEnd (-1)) := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
  · have h := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_norm_sub_self_nhdsNE (a : ℂ)))
    refine (h.mono_left (nhdsWithin_mono _ fun z hz => hz.2)).congr fun z => ?_
    simp [Complex.log_re]
  · filter_upwards [self_mem_nhdsWithin] with z hz
    refine log_mem_endStrip ?_
    simpa [upperHalf] using hz.1

/-- A function that decays exponentially tends to zero with its derivative. -/
theorem _root_.KnotContact.IsExpDecaying.tendsto {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {σ : ℝ} {g : ℂ → F} (h : IsExpDecaying σ g) :
    Tendsto g (stripEnd σ) (𝓝 0) ∧ Tendsto (fderivWithin ℝ g endStrip) (stripEnd σ) (𝓝 0) := by
  have key : ∀ n : ℕ,
      Tendsto (fun w => ‖iteratedFDerivWithin ℝ n g endStrip w‖) (stripEnd σ) (𝓝 0) := by
    intro n
    obtain ⟨δ, hδ, C, R, hC⟩ := h n
    have h1 : Tendsto (fun w : ℂ => σ * w.re) (stripEnd σ) atTop :=
      tendsto_comap.mono_left inf_le_left
    have h2 : Tendsto (fun w : ℂ => C * Real.exp (-δ * (σ * w.re))) (stripEnd σ) (𝓝 (C * 0)) :=
      (Real.tendsto_exp_atBot.comp (h1.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul C
    rw [mul_zero] at h2
    refine squeeze_zero' (.of_forall fun w => norm_nonneg _) ?_ h2
    filter_upwards [mem_inf_of_right (mem_principal_self _), h1.eventually_ge_atTop R]
      with w hw hw' using hC w hw hw'
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.2 ((key 0).congr fun w =>
    norm_iteratedFDerivWithin_zero), tendsto_zero_iff_norm_tendsto_zero.2 ((key 1).congr' ?_)⟩
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    using norm_iteratedFDerivWithin_one _ (uniqueDiffOn_endStrip w hw)

/-- The cylinder over a chord in either direction is one over a segment of the flow. -/
theorem stripCylinder_eq (c : Chord L × Bool) : stripCylinder c =
    flowCylinder (bif c.2 then reebFlow c.1.length c.1.start else c.1.start)
      ((chordCylinders L).action c) := by
  obtain ⟨c, b⟩ := c
  funext w
  cases b
  · rfl
  · have h1 : (Real.pi * Complex.I - w).im / Real.pi * c.length =
        c.length + w.im / Real.pi * -c.length := by
      have hπ := Real.pi_ne_zero
      simp
      field_simp
      ring
    have h2 : c.length / Real.pi * (Real.pi * Complex.I - w).re = -c.length / Real.pi * w.re := by
      simp
      ring
    refine Prod.ext ?_ (congrArg (Real.exp · • c.start.2) h2)
    exact (congrArg (c.start.1 + · • c.start.2) h1).trans (by rw [add_smul, ← add_assoc]; rfl)

variable {u : ℂ → Phase} {D : Set ℂ} {a σ A : ℝ} {x₀ : Phase}

theorem exp_mem_upperHalf {w : ℂ} (hw : w ∈ endStrip) (a : ℝ) : a + Complex.exp w ∈ upperHalf := by
  change 0 ≤ (a + Complex.exp w).im
  rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.exp_im]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_mem_Icc hw)

/-- At an end the integrand of the action in the coordinate `log (z - a)` has a limit. -/
theorem tendsto_form (hT : T ∈ cylindricalTargets J) (hu : ContDiffOn ℝ ∞ u (D ∩ upperHalf))
    (hD : IsOpen D) (h0 : MapsTo u (D ∩ upperHalf) punctured) (hx₀ : ‖x₀.2‖ = 1)
    (haD : ∀ᶠ w in stripEnd σ, (a + Complex.exp w : ℂ) ∈ D)
    (h : IsAsymptoticToCylinder u a σ (flowCylinder x₀ A)) :
    Tendsto (fun w => T.form (u (a + Complex.exp w)) (fderivWithin ℝ u upperHalf (a + Complex.exp w)
      (Complex.exp w * Complex.I))) (stripEnd σ) (𝓝 (A / Real.pi)) := by
  obtain ⟨s, hs, hg⟩ := h
  set U := flowCylinder x₀ A with hU
  set g : ℂ → Phase := fun w => ((u (a + Complex.exp w)).1 - (U w).1,
    ‖(U w).2‖⁻¹ • ((u (a + Complex.exp w)).2 - s • (U w).2)) with hgdef
  obtain ⟨h1, h2⟩ := hg.tendsto
  have he : x₀.2 ≠ 0 := norm_ne_zero_iff.1 (hx₀ ▸ one_ne_zero)
  have h3 : Tendsto (fun w => ‖s • x₀.2 + (g w).2‖⁻¹ • (s • x₀.2 + (g w).2)) (stripEnd σ)
      (𝓝 x₀.2) := by
    have h4 : Tendsto (fun w => s • x₀.2 + (g w).2) (stripEnd σ) (𝓝 (s • x₀.2)) := by
      simpa using (tendsto_const_nhds (x := s • x₀.2)).add h1.snd_nhds
    have h5 := (h4.norm.inv₀ (norm_ne_zero_iff.2 (smul_ne_zero hs.ne' he))).smul h4
    rwa [norm_smul, hx₀, mul_one, Real.norm_of_nonneg hs.le, inv_smul_smul₀ hs.ne'] at h5
  have h4 : Tendsto (fun w => (fderivWithin ℝ g endStrip w Complex.I).1 + (A / Real.pi) • x₀.2)
      (stripEnd σ) (𝓝 ((A / Real.pi) • x₀.2)) := by
    simpa using (h2.eval_const Complex.I).fst_nhds.add_const
      ((A / Real.pi) • x₀.2)
  have h5 := h3.inner h4 (𝕜 := ℝ)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hx₀, one_pow, mul_one] at h5
  refine h5.congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _), haD] with w hw hwD
  have hz := exp_mem_upperHalf hw a
  have hp := h0 ⟨hwD, hz⟩
  have hU' : HasFDerivAt U (flowLineDeriv x₀ A 1 w) w := by
    have h6 : U = flowLine x₀ A 1 := by
      funext w
      simp [hU, flowLine, flowCylinder]
    rw [h6]
    exact hasFDerivAt_flowLine w
  have hud : DifferentiableWithinAt ℝ u upperHalf (a + Complex.exp w) :=
    ((hu.contDiffWithinAt ⟨hwD, hz⟩).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hD.mem_nhds hwD)) self_mem_nhdsWithin)
  have hexp := ((Complex.hasDerivAt_exp w).const_add (a : ℂ)).hasFDerivAt.restrictScalars ℝ
  have hu' : HasFDerivWithinAt (fun w => u (a + Complex.exp w)) _ endStrip w :=
    hud.hasFDerivWithinAt.comp w hexp.hasFDerivWithinAt fun w hw => exp_mem_upperHalf hw a
  have hUw : (U w).2 ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' he
  have hUd := hU'.hasFDerivWithinAt (s := endStrip)
  have hgd : DifferentiableWithinAt ℝ g endStrip w :=
    (hu'.fst.sub hUd.fst).differentiableWithinAt.prodMk
      (((hUd.snd.differentiableWithinAt.norm ℝ hUw).inv (norm_ne_zero_iff.2 hUw)).smul
        (hu'.snd.sub (hUd.snd.const_smul s)).differentiableWithinAt)
  have h6 := congrArg (fun D : ℂ →L[ℝ] Space => D Complex.I)
    ((uniqueDiffOn_endStrip w hw).eq hgd.hasFDerivWithinAt.fst (hu'.fst.sub hUd.fst))
  have h7 : ‖(U w).2‖⁻¹ • (U w).2 = x₀.2 := by
    rw [norm_flowCylinder hx₀]
    exact inv_smul_smul₀ (Real.exp_pos _).ne' _
  have h8 : s • x₀.2 + (g w).2 = ‖(U w).2‖⁻¹ • (u (a + Complex.exp w)).2 := by
    simp only [hgdef, smul_sub, smul_comm _ s, h7, add_sub_cancel]
  simp [flowLineDeriv] at h6
  rw [h6, sub_add_cancel, Target.form, hT.2 hp, h8, norm_smul, norm_inv, norm_norm, mul_inv,
    inv_inv, smul_smul, mul_right_comm, mul_inv_cancel₀ (norm_ne_zero_iff.2 hUw), one_mul,
    real_inner_smul_left, mul_comm Complex.I]

/-- **Actions at an end** tend to the length of the chord. -/
theorem tendsto_halfAction_end (hT : T ∈ cylindricalTargets J)
    (hu : ContDiffOn ℝ ∞ u (D ∩ upperHalf)) (hD : IsOpen D)
    (h0 : MapsTo u (D ∩ upperHalf) punctured) (hx₀ : ‖x₀.2‖ = 1)
    (haD : ∀ᶠ w in stripEnd σ, (a + Complex.exp w : ℂ) ∈ D)
    (h : IsAsymptoticToCylinder u a σ (flowCylinder x₀ A)) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl : ∀ᶠ r in l, 0 < r) (hl' : Tendsto (fun r => σ * Real.log r) l atTop) :
    Tendsto (T.halfAction u a) l (𝓝 A) := by
  have hF := tendsto_form hT hu hD h0 hx₀ haD h
  set F : ℂ → ℝ := fun w => T.form (u (a + Complex.exp w)) (fderivWithin ℝ u upperHalf
    (a + Complex.exp w) (Complex.exp w * Complex.I))
  have hq : Tendsto (fun p : ℝ × ℝ => (Real.log p.1 + p.2 * Complex.I : ℂ)) (l ×ˢ 𝓟 (Icc 0 Real.pi))
      (stripEnd σ) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
    · exact (hl'.comp tendsto_fst).congr fun p => by simp
    · filter_upwards [tendsto_snd.eventually (mem_principal_self _)] with p hp
      simpa [endStrip] using hp
  have hr : ∀ {r : ℝ}, 0 < r → T.halfAction u a r =
      ∫ t in (0 : ℝ)..Real.pi, F (Real.log r + t * Complex.I) := fun {r} hr => by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [F, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
  have hA : ∫ _ in (0 : ℝ)..Real.pi, A / Real.pi = A := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_div_cancel₀ _ Real.pi_ne_zero]
  rw [← hA]
  refine Tendsto.congr' (hl.mono fun r h => (hr h).symm) ?_
  have hsub : uIoc (0 : ℝ) Real.pi ⊆ Icc 0 Real.pi :=
    uIoc_subset_uIcc.trans (uIcc_of_le Real.pi_pos.le).subset
  have hw : ContDiffOn ℝ ∞ T.weight punctured := ContDiffOn.congr (fun x hx =>
    ((contDiff_snd.contDiffAt.norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).contDiffWithinAt) hT.2
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => ‖A / Real.pi‖ + 1) ?_ ?_ intervalIntegrable_const (ae_of_all _ fun t ht => ?_)
  · filter_upwards [eventually_prod_principal_iff.1 (hq.eventually haD)] with r hr
    exact ((Target.continuousOn_form hw hu hD uniqueDiffOn_upperHalf h0
      (γ := fun t : ℝ => a + Complex.exp (Real.log r + t * Complex.I))
      (γ' := fun t : ℝ => Complex.exp (Real.log r + t * Complex.I) * Complex.I)
      (by fun_prop) (by fun_prop) fun t ht => ⟨hr t ht, exp_mem_upperHalf
        (by simpa [endStrip] using ht) a⟩).aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono hsub le_rfl)
  · filter_upwards [eventually_prod_principal_iff.1
      (hq.eventually (hF.norm.eventually_le_const (lt_add_one _)))] with r hr
    exact ae_of_all _ fun t ht => hr t (hsub ht)
  · exact hF.comp (hq.comp (tendsto_id.prodMk (tendsto_principal.2 (.of_forall fun _ => hsub ht))))

/-- At an end a disc tends to a translate of the cylinder. -/
theorem exists_tendsto_relDist {U : ℂ → Phase} (h : IsAsymptoticToCylinder u a σ U) :
    ∃ s : ℝ, 0 < s ∧ Tendsto (fun w => relDist (u (a + Complex.exp w)) (scaleFibre s (U w)))
      (stripEnd σ) (𝓝 0) := by
  obtain ⟨s, hs, hg⟩ := h
  have h1 := hg.tendsto.1
  refine ⟨s, hs, ?_⟩
  have h2 := h1.fst_nhds.norm.add (h1.snd_nhds.norm.const_mul s⁻¹)
  simp only [Prod.fst_zero, Prod.snd_zero, norm_zero, mul_zero, add_zero] at h2
  refine h2.congr fun w => ?_
  simp only [relDist, scaleFibre, norm_smul, norm_inv, norm_norm, mul_inv,
    Real.norm_of_nonneg hs.le, mul_assoc]

/-- The cylinders stay in a ball that contains the ends of the chords. -/
theorem norm_stripCylinder_le (hR : ∀ x ∈ L, ‖x.1‖ ≤ R) (c : Chord L × Bool) {w : ℂ}
    (hw : w ∈ endStrip) : ‖(stripCylinder c w).1‖ ≤ R := by
  have key : ∀ v ∈ endStrip, ‖(flowCylinder c.1.start c.1.length v).1‖ ≤ R := by
    intro v hv
    have h0 : ‖c.1.start.1 + c.1.length • c.1.start.2‖ ≤ R :=
      hR (reebFlow c.1.length c.1.start) c.1.finish_mem
    have h1 := (convex_closedBall (0 : Space) R).add_smul_mem
      (mem_closedBall_zero_iff.2 (hR _ c.1.start_mem)) (mem_closedBall_zero_iff.2 h0)
      ⟨div_nonneg hv.1 Real.pi_pos.le, (div_le_one Real.pi_pos).2 hv.2⟩
    rw [smul_smul] at h1
    exact mem_closedBall_zero_iff.1 h1
  obtain ⟨c, b⟩ := c
  cases b
  · exact key w hw
  · exact key _ (by simpa [endStrip, and_comm] using hw)

/-- A limit at an end in the coordinate `w`, for cylinders in the coordinate `z`. -/
theorem tendsto_relDist_map {s : ℝ} {c : Chord L × Bool} {l : Filter ℂ}
    (h : Tendsto (fun w => relDist (u (a + Complex.exp w)) (scaleFibre s (stripCylinder c w)))
      (stripEnd σ) (𝓝 0)) (hl : Tendsto (fun z => Complex.log (z - a)) l (stripEnd σ))
    (hl' : ∀ᶠ z in l, z ∈ upperHalf ∧ z ≠ a) :
    Tendsto (fun z => relDist (u z) (scaleFibre s ((chordCylinders L).map c (z - a)))) l (𝓝 0) := by
  refine (h.comp hl).congr' ?_
  filter_upwards [hl'] with z ⟨hz, hza⟩
  have h0 : z - a ≠ 0 := sub_ne_zero.2 hza
  have h1 : halfLog (z - a) = Complex.log (z - a) :=
    halfLog_eq_log (by simpa [upperHalf] using hz) h0
  rw [Function.comp_apply, Complex.exp_log h0, add_sub_cancel, ← h1]
  rfl

/-- Near an end a disc stays in a ball that is slightly larger than that of the cylinders. -/
theorem eventually_norm_le (hR : ∀ x ∈ L, ‖x.1‖ ≤ R) {s : ℝ} {c : Chord L × Bool} {l : Filter ℂ}
    (h : Tendsto (fun z => relDist (u z) (scaleFibre s ((chordCylinders L).map c (z - a)))) l (𝓝 0))
    (hl : ∀ᶠ z in l, z ∈ upperHalf ∧ z ≠ a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in l, ‖(u z).1‖ ≤ R + ε := by
  filter_upwards [h.eventually_lt_const hε, hl] with z h1 ⟨hz, hza⟩
  have hz' : z - a ∈ upperHalf := by simpa [upperHalf] using hz
  have h2 : ‖((chordCylinders L).map c (z - a)).1‖ ≤ R := norm_stripCylinder_le hR c
    (halfLog_eq_log hz' (sub_ne_zero.2 hza) ▸ log_mem_endStrip hz')
  have h3 : ‖(u z).1 - ((chordCylinders L).map c (z - a)).1‖ ≤ ε :=
    (le_add_of_nonneg_right (by positivity)).trans h1.le
  linarith [norm_sub_norm_le (u z).1 ((chordCylinders L).map c (z - a)).1]

theorem tendsto_exp_infinity : Tendsto Complex.exp (stripEnd 1) (cobounded ℂ) := by
  refine tendsto_norm_atTop_iff_cobounded.1 ?_
  refine (Real.tendsto_exp_atTop.comp (tendsto_comap.mono_left inf_le_left)).congr fun w => ?_
  simp [Complex.norm_exp]

theorem tendsto_exp_zero : Tendsto Complex.exp (stripEnd (-1)) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_comap.mono_left inf_le_left))).congr fun w => ?_
  simp [Complex.norm_exp]

/-- A disc is a curve on the half plane without its punctures. -/
theorem _root_.KnotContact.IsDisc.isCurve {k : ℕ} {x : Fin k → ℝ} {U : ℂ → Phase}
    {E : Fin k → ℂ → Phase} (hu : IsDisc L J x u U E) :
    IsCurve J L upperHalf {z : ℂ | ∀ i, z ≠ (x i : ℂ)} u where
  isOpen := by simpa only [ofPred_forall] using isOpen_iInter_of_finite fun i => isOpen_ne
  contDiffOn := hu.contDiffOn.mono fun z hz => ⟨hz.2, hz.1⟩
  mapsTo z hz := hu.fibre_ne_zero z ⟨hz.2, hz.1⟩
  holomorphic z hz := hu.holomorphic z ⟨hz.2, hz.1⟩
  boundary z hz := by
    have hz0 : z = (z.re : ℂ) := Complex.ext rfl (frontier_upperHalf.subset hz.2)
    rw [hz0]
    exact hu.boundary z.re fun i hi => hz.1 i (hz0.trans (congrArg _ hi))

/-- The discs of a cylindrical structure that is standard far away are discs of the setting. -/
theorem hasCylinderEnds_of_isDisc (hT : T ∈ cylindricalTargets J) (hR : ∀ x ∈ L, ‖x.1‖ ≤ R)
    (h₀ : 0 ≤ R)
    (hstd : ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → ∀ v : Phase,
      J x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)))
    {k : ℕ} {x : Fin k → ℝ} {c : Chord L × Bool} {e : Fin k → Chord L × Bool} {u : ℂ → Phase}
    (hu : IsDisc L J x u (stripCylinder c) fun j => stripCylinder (e j))
    {e' : ℝ → Chord L × Bool} (he : ∀ j, e' (x j) = e j) :
    HasCylinderEnds T L R (chordCylinders L) (Finset.univ.image x) c e' u := by
  set Z := Finset.univ.image x with hZ
  have hZx : ∀ z : ℂ, (∀ b ∈ Z, z ≠ (b : ℂ)) ↔ ∀ i, z ≠ (x i : ℂ) := fun z => by simp [hZ]
  have hc : IsCurve T.acs L upperHalf {z : ℂ | ∀ b ∈ Z, z ≠ (b : ℂ)} u := by
    simp only [hZx]
    exact { hu.isCurve with
      holomorphic := fun z hz => by
        rw [hT.1 (hu.isCurve.mapsTo hz)]
        exact hu.isCurve.holomorphic z hz }
  have hx₀ : ∀ c : Chord L × Bool,
      ‖(bif c.2 then reebFlow c.1.length c.1.start else c.1.start).2‖ = 1 := by
    rintro ⟨c, b⟩
    cases b <;> exact c.norm_start
  obtain ⟨s, hs, hs'⟩ := exists_tendsto_relDist hu.asymptotic_top
  have hl : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, z ∈ upperHalf ∧ z ≠ ((0 : ℝ) : ℂ) := by
    filter_upwards [mem_inf_of_right (mem_principal_self _),
      (eventually_ne_cobounded ((0 : ℝ) : ℂ)).filter_mono inf_le_left] with z h1 h2 using ⟨h1, h2⟩
  have hs'' := tendsto_relDist_map hs' (by simpa using tendsto_log_infinity) hl
  have hl' : ∀ b : ℝ, ∀ᶠ z in 𝓝[upperHalf \ {(b : ℂ)}] (b : ℂ), z ∈ upperHalf ∧ z ≠ b := fun b =>
    self_mem_nhdsWithin
  have hends : ∀ b ∈ Z, ∃ s : ℝ, 0 < s ∧
      Tendsto (fun z => relDist (u z) (scaleFibre s ((chordCylinders L).map (e' b) (z - b))))
        (𝓝[upperHalf \ {(b : ℂ)}] b) (𝓝 0) := by
    intro b hb
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨s, hs, h⟩ := exists_tendsto_relDist (hu.asymptotic j)
    rw [he]
    exact ⟨s, hs, tendsto_relDist_map h (tendsto_log_sub _) (hl' _)⟩
  refine ⟨⟨hc, fun z hz => norm_le_of_standard h₀ hR (fun x hx hRx v => ?_) hc
    (fun ε hε => eventually_norm_le hR hs'' hl hε) (fun b hb ε hε => ?_) z hz.2 hz.1⟩,
    ⟨s, hs, by simpa using hs''⟩, ?_, hends, fun b hb => ?_⟩
  · rw [hT.1 hx, hstd x hx hRx]
  · obtain ⟨s, -, h⟩ := hends b hb
    exact eventually_norm_le hR h (hl' b) hε
  · refine tendsto_halfAction_end hT hc.contDiffOn hc.isOpen hc.mapsTo (hx₀ c) ?_
      (stripCylinder_eq c ▸ hu.asymptotic_top) (eventually_gt_atTop 0)
      (by simpa using Real.tendsto_log_atTop)
    filter_upwards [tendsto_exp_infinity.eventually ((eventually_all_finset Z).2 fun b _ =>
      eventually_ne_cobounded (b : ℂ))] with w hw b hb
    simpa using hw b hb
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    rw [he]
    refine tendsto_halfAction_end hT hc.contDiffOn hc.isOpen hc.mapsTo (hx₀ (e j)) ?_
      (stripCylinder_eq (e j) ▸ hu.asymptotic j) self_mem_nhdsWithin ?_
    · refine (eventually_all_finset Z).2 fun b _ => ?_
      by_cases hb : b = x j
      · exact .of_forall fun w h => Complex.exp_ne_zero w (by simp [hb] at h)
      · have h1 : Tendsto (fun w => (x j : ℂ) + Complex.exp w) (stripEnd (-1)) (𝓝 (x j)) := by
          simpa using tendsto_exp_zero.const_add (x j : ℂ)
        exact h1.eventually_ne (by exact_mod_cast Ne.symm hb)
    · simpa using Real.tendsto_log_nhdsGT_zero

end KnotContact.Compactness
