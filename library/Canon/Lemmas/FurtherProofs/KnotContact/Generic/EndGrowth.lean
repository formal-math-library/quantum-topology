/-
How discs of cobordisms and their area forms grow at the ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Rescaling
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CobordismGauge

/-!
# The growth of discs of cobordisms

At the positive punctures of a disc of a cobordism the covectors tend to infinity.  At the negative
ones they tend to zero, like a power of the distance, and the gradient is at most inverse to the
distance.  So the area form is integrable where the covectors are bounded.

## Main results

* `KnotContact.Cobordism.Disc.tendsto_norm_infinity`,
  `KnotContact.Cobordism.Disc.tendsto_norm_puncture`: the covectors at the ends.
* `KnotContact.Cobordism.Disc.integrableOn_of_norm_lt`: the area form is integrable.
-/

open Set MeasureTheory Filter Topology Bornology Asymptotics
open scoped ContDiff
open KnotContact.Compactness (gradientSize stripEnd)

noncomputable section

namespace KnotContact

/-- A linear map of the plane composed with the multiplication by a number. -/
theorem norm_mul_norm_le_comp_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℂ →L[ℝ] E) {c : ℂ} (hc : c ≠ 0) :
    ‖c‖ * ‖A‖ ≤ ‖A.comp (ContinuousLinearMap.mul ℝ ℂ c)‖ := by
  rw [← le_inv_mul_iff₀ (norm_pos_iff.2 hc)]
  refine A.opNorm_le_bound (by positivity) fun v => ?_
  have h := (A.comp (ContinuousLinearMap.mul ℝ ℂ c)).le_opNorm (c⁻¹ * v)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', mul_inv_cancel_left₀ hc,
    norm_mul, norm_inv] at h
  linarith

/-- At an end the gradient is at most inverse to the distance from the puncture. -/
theorem IsAsymptoticToCylinder.exists_gradientSize_le {u U : ℂ → Phase} {a σ κ R : ℝ}
    (hU : IsCylinderMap U κ) (hσ : σ = 1 ∨ σ = -1)
    (hu : ContDiffOn ℝ ∞ (fun w => u (a + Complex.exp w)) {w ∈ endStrip | R ≤ σ * w.re})
    (h : IsAsymptoticToCylinder u a σ U) : ∃ C N : ℝ, ∀ w ∈ endStrip, N ≤ σ * w.re →
      ‖Complex.exp w‖ * gradientSize upperHalf u (a + Complex.exp w) ≤ C := by
  set G : Phase × (ℂ →L[ℝ] Phase) × Unit → (ℂ →L[ℝ] Space) × (ℂ →L[ℝ] Space) := fun q =>
    ((ContinuousLinearMap.fst ℝ Space Space).comp q.2.1,
      ‖q.1.2‖⁻¹ • (ContinuousLinearMap.snd ℝ Space Space).comp q.2.1) with hG
  have hGs : ContDiffOn ℝ ∞ G {q | q.1.2 ≠ 0} := by
    have h1 : ContDiffOn ℝ ∞ (fun q : Phase × (ℂ →L[ℝ] Phase) × Unit => ‖q.1.2‖⁻¹)
        {q | q.1.2 ≠ 0} :=
      (contDiff_fst.snd.contDiffOn.norm ℝ fun q hq => hq).inv fun q hq => norm_ne_zero_iff.2 hq
    exact (contDiff_const.clm_comp contDiff_snd.fst).contDiffOn.prodMk
      (h1.smul (contDiff_const.clm_comp contDiff_snd.fst).contDiffOn)
  have hGc (c : ℝ) (x : Phase) (A : ℂ →L[ℝ] Phase) (e : Unit) (hc : 0 < c) (hx : x.2 ≠ 0) :
      G (scaleFibre c x, (Compactness.fibreScaling c).comp A, e) = G (x, A, e) := by
    refine Prod.ext rfl ?_
    change ‖c • x.2‖⁻¹ • (c • (ContinuousLinearMap.snd ℝ Space Space).comp A) = _
    rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv_rev, inv_mul_cancel_right₀ hc.ne']
  obtain ⟨δ, hδ, C, N, hC⟩ := isExpDecaying_comp_fderivWithin hGs hGc hU hσ hu h (e := fun _ => 0)
    (fun n => ⟨1, one_pos, 0, 0, fun w _ _ => by rw [iteratedFDerivWithin_fun_zero]; simp⟩)
    contDiffOn_const 0
  have hdU : ContDiff ℝ ∞ (fderiv ℝ U) := hU.1.fderiv_right (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Real.pi)
    (f := fun θ : ℝ => G (U (θ * Complex.I), fderiv ℝ U (θ * Complex.I), 0))
    (hGs.continuousOn.comp ((hU.1.continuous.comp (by fun_prop)).prodMk
      ((hdU.continuous.comp (by fun_prop)).prodMk continuous_const)).continuousOn
        fun θ _ => hU.2.1 _)
  refine ⟨2 * (M + |C|), max N (max 0 (R + 1)), fun w hw hN => ?_⟩
  simp only [max_le_iff] at hN
  have h1 := hC w hw hN.1
  rw [norm_iteratedFDerivWithin_zero] at h1
  have hd : DifferentiableWithinAt ℝ (fun w => u (a + Complex.exp w)) endStrip w :=
    (contDiffWithinAt_of_end hu hw (by linarith)).differentiableWithinAt (by simp)
  have h2 : fderivWithin ℝ (fun w => u (a + Complex.exp w)) endStrip w =
      (fderivWithin ℝ u upperHalf (a + Complex.exp w)).comp
        (ContinuousLinearMap.mul ℝ ℂ (Complex.exp w)) :=
    ContinuousLinearMap.ext fun v => fderivWithin_comp_exp hw hd v
  rw [h2] at h1
  have h3 : C * Real.exp (-δ * (σ * w.re)) ≤ |C| :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith [hN.2.1])))
  have h4 := (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hM w.im hw) (h1.trans h3))
  have h5 := norm_mul_norm_le_comp_mul ((ContinuousLinearMap.fst ℝ Space Space).comp
    (fderivWithin ℝ u upperHalf (a + Complex.exp w))) (Complex.exp_ne_zero w)
  have h6 := norm_mul_norm_le_comp_mul (‖(u (a + Complex.exp w)).2‖⁻¹ •
    (ContinuousLinearMap.snd ℝ Space Space).comp (fderivWithin ℝ u upperHalf (a + Complex.exp w)))
      (Complex.exp_ne_zero w)
  rw [norm_smul, norm_inv, norm_norm] at h6
  rw [gradientSize, mul_add, two_mul]
  exact add_le_add (h5.trans ((norm_fst_le _).trans h4)) (h6.trans ((norm_snd_le _).trans h4))

variable {u U : ℂ → Phase} {a σ κ : ℝ}

/-- At a positive puncture the covectors tend to infinity. -/
theorem IsAsymptoticToCylinder.tendsto_norm (hU : IsCylinderMap U κ) (hσ : σ = 1 ∨ σ = -1)
    (hκ : 0 < σ * κ) (h : IsAsymptoticToCylinder u a σ U) :
    Tendsto (fun w => ‖(u (a + Complex.exp w)).2‖) (stripEnd σ) atTop := by
  obtain ⟨b, hb, R, hR⟩ := h.exists_norm_le hU
  obtain ⟨θ, -, hθ⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 Real.pi_pos.le)
    (f := fun θ : ℝ => ‖(U (θ * Complex.I)).2‖)
    (continuous_norm.comp (hU.1.continuous.snd.comp (by fun_prop))).continuousOn
  have hm : 0 < ‖(U (θ * Complex.I)).2‖ := norm_pos_iff.2 (hU.2.1 _)
  have h1 : Tendsto (fun w : ℂ => σ * w.re) (stripEnd σ) atTop :=
    tendsto_comap.mono_left inf_le_left
  refine tendsto_atTop_mono' _ ?_ ((Real.tendsto_exp_atTop.comp
    (h1.const_mul_atTop hκ)).const_mul_atTop (mul_pos hb hm))
  filter_upwards [mem_inf_of_right (mem_principal_self _), h1.eventually_ge_atTop R] with w hw hw'
  refine le_trans ?_ (hR w hw hw').1
  have h2 : σ * κ * (σ * w.re) = κ * w.re := by rcases hσ with rfl | rfl <;> ring
  rw [mul_assoc, hU.eq_scaleFibre w, Function.comp_apply, h2]
  refine mul_le_mul_of_nonneg_left ?_ hb.le
  change _ ≤ ‖Real.exp (κ * w.re) • (U (w.im * Complex.I)).2‖
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  exact mul_le_mul_of_nonneg_left (hθ hw) (Real.exp_pos _).le

variable {K : SpaceKnot} {p : Space} {c : LinkChord K p} {R : ℝ}

/-- At a negative puncture the covectors tend to zero, and the area form is integrable. -/
theorem IsAsymptoticToCylinder.exists_isBigO
    (h : IsAsymptoticToCylinder u a (-1) (c.cylinder false))
    (hu : ContDiffOn ℝ ∞ (fun w => u (a + Complex.exp w)) {w ∈ endStrip | R ≤ -1 * w.re}) :
    Tendsto (fun z => ‖(u z).2‖) (𝓝[upperHalf \ {(a : ℂ)}] (a : ℂ)) (𝓝 0) ∧ ∃ s : ℝ, -2 < s ∧
      (fun z => ‖(u z).2‖ * gradientSize upperHalf u z ^ 2) =O[𝓝[upperHalf \ {(a : ℂ)}] (a : ℂ)]
        fun z => ‖z - a‖ ^ s := by
  have hU := c.isCylinderMap false
  obtain ⟨b, hb, N, hN⟩ := h.exists_norm_le hU
  obtain ⟨C, N', hC⟩ := h.exists_gradientSize_le hU (.inr rfl) hu
  set ℓ := c.length / Real.pi with hℓ
  have hℓ0 : 0 < ℓ := div_pos c.length_pos Real.pi_pos
  have h1 : ∀ᶠ w in stripEnd (-1), ‖(u (a + Complex.exp w)).2‖ ≤ 3 * b * ‖Complex.exp w‖ ^ ℓ ∧
      ‖Complex.exp w‖ * gradientSize upperHalf u (a + Complex.exp w) ≤ C := by
    have h2 : Tendsto (fun w : ℂ => -1 * w.re) (stripEnd (-1)) atTop :=
      tendsto_comap.mono_left inf_le_left
    filter_upwards [mem_inf_of_right (mem_principal_self _), h2.eventually_ge_atTop N,
      h2.eventually_ge_atTop N'] with w hw h3 h4
    refine ⟨(hN w hw h3).2.trans_eq ?_, hC w hw h4⟩
    rw [c.norm_cylinder, Complex.norm_exp, ← Real.exp_mul]
    simp [hℓ, mul_comm]
  have h2 : ∀ᶠ z in 𝓝[upperHalf \ {(a : ℂ)}] (a : ℂ), ‖(u z).2‖ ≤ 3 * b * ‖z - a‖ ^ ℓ ∧
      ‖z - a‖ * gradientSize upperHalf u z ≤ C := by
    filter_upwards [(Compactness.tendsto_log_sub a).eventually h1, self_mem_nhdsWithin]
      with z hz hz'
    rwa [Complex.exp_log (sub_ne_zero.2 hz'.2), add_sub_cancel] at hz
  refine ⟨?_, ℓ - 2, by linarith, .of_bound (3 * b * C ^ 2) ?_⟩
  · have h3 : Tendsto (fun z : ℂ => 3 * b * ‖z - a‖ ^ ℓ) (𝓝[upperHalf \ {(a : ℂ)}] (a : ℂ))
        (𝓝 0) := by
      have h4 : Tendsto (fun z : ℂ => ‖z - a‖) (𝓝 (a : ℂ)) (𝓝 0) := by
        simpa using ((continuous_id.sub continuous_const).norm.tendsto (a : ℂ) :
          Tendsto (fun z : ℂ => ‖z - a‖) _ _)
      have h5 := ((h4.rpow_const (.inr hℓ0.le)).const_mul (3 * b)).mono_left
        (nhdsWithin_le_nhds (s := upperHalf \ {(a : ℂ)}))
      rwa [Real.zero_rpow hℓ0.ne', mul_zero] at h5
    exact squeeze_zero' (.of_forall fun z => norm_nonneg _) (h2.mono fun z hz => hz.1) h3
  · filter_upwards [h2, self_mem_nhdsWithin] with z hz hz'
    have h3 : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hz'.2)
    have h4 : 0 ≤ ‖z - a‖ * gradientSize upperHalf u z :=
      mul_nonneg h3.le (Compactness.gradientSize_nonneg _ _ _)
    have h5 := mul_le_mul hz.1 (pow_le_pow_left₀ h4 hz.2 2) (by positivity) (by positivity)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.rpow_sub h3, Real.rpow_two, mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith

namespace Cobordism.Disc

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} (D : C.Disc) {M : Set ℂ} {r : ℝ}

/-- At infinity the covectors tend to infinity. -/
theorem tendsto_norm_infinity :
    Tendsto (fun z => ‖(D.toFun z).2‖) (cobounded ℂ ⊓ 𝓟 upperHalf) atTop := by
  have h := (IsAsymptoticToCylinder.tendsto_norm ((D.top.isCylinderMap false).lift C.map.symm)
    (.inl rfl) (by simpa using div_pos D.top.length_pos Real.pi_pos) D.isDisc.asymptotic_top).comp
      Compactness.tendsto_log_infinity
  refine h.congr' ?_
  filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ))] with z hz
  simp [Complex.exp_log hz]

/-- At a finite puncture the covectors tend to infinity or to zero, and in the second case the area
form is integrable. -/
theorem tendsto_norm_puncture (i : Fin D.arity) :
    Tendsto (fun z => ‖(D.toFun z).2‖)
        (𝓝[upperHalf \ {(D.puncture i : ℂ)}] (D.puncture i : ℂ)) atTop ∨
      Tendsto (fun z => ‖(D.toFun z).2‖)
        (𝓝[upperHalf \ {(D.puncture i : ℂ)}] (D.puncture i : ℂ)) (𝓝 0) ∧ ∃ s : ℝ, -2 < s ∧
      (fun z => ‖(D.toFun z).2‖ * gradientSize upperHalf D.toFun z ^ 2)
        =O[𝓝[upperHalf \ {(D.puncture i : ℂ)}] (D.puncture i : ℂ)]
        fun z => ‖z - D.puncture i‖ ^ s := by
  have h := D.isDisc.asymptotic i
  rcases hc : D.chord i with c | c <;> rw [hc] at h
  · obtain ⟨R, -, hus⟩ := D.isDisc.exists_contDiffOn_exp (D.puncture i) (σ := -1) (by simp)
    exact .inr (h.exists_isBigO hus)
  · refine .inl (((IsAsymptoticToCylinder.tendsto_norm ((c.isCylinderMap true).lift C.map.symm)
      (.inr rfl) (by simpa using div_pos c.length_pos Real.pi_pos) h).comp
        (Compactness.tendsto_log_sub _)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [Complex.exp_log (sub_ne_zero.2 hz.2)]

theorem subset_puncturedHalf (hM : ∀ z ∈ M, 0 < z.im) : M ⊆ puncturedHalf D.puncture :=
  fun z hz => ⟨(hM z hz).le, fun i h => by simpa [h] using hM z hz⟩

theorem continuousOn_gradientSize :
    ContinuousOn (gradientSize upperHalf D.toFun) (puncturedHalf D.puncture) := by
  have h1 : puncturedHalf D.puncture = (range fun i => (D.puncture i : ℂ))ᶜ ∩ upperHalf := by
    ext z
    simp [puncturedHalf, upperHalf, and_comm, eq_comm]
  have h2 := D.isDisc.contDiffOn
  have h3 := D.isDisc.fibre_ne_zero
  rw [h1] at h2 h3 ⊢
  exact Compactness.continuousOn_gradientSize h2 (finite_range _).isClosed.isOpen_compl
    ScaledHalfPlane.uniqueDiffOn_upperHalf h3

/-- A part of a disc with bounded covectors near the points of its closure. -/
theorem exists_isBigO_of_mem_closure (hM : ∀ z ∈ M, 0 < z.im) (hr : ∀ z ∈ M, ‖(D.toFun z).2‖ < r)
    {a : ℂ} (ha : a ∈ closure M) :
    (∃ s : ℝ, -2 < s ∧ (fun z => ‖(D.toFun z).2‖ * gradientSize upperHalf D.toFun z ^ 2)
      =O[𝓝[M] a] fun z => ‖z - a‖ ^ s) ∧
    (a ∈ puncturedHalf D.puncture ∨ Tendsto (fun z => ‖(D.toFun z).2‖) (𝓝[M] a) (𝓝 0)) := by
  have := mem_closure_iff_nhdsWithin_neBot.1 ha
  have hMp := D.subset_puncturedHalf hM
  by_cases hap : a ∈ puncturedHalf D.puncture
  · refine ⟨⟨0, by norm_num, ?_⟩, .inl hap⟩
    have h1 := ((D.isDisc.contDiffOn.continuousOn.snd.norm.mul
      (D.continuousOn_gradientSize.pow 2)) a hap).mono hMp
    simpa using h1.isBigO_one ℝ
  · obtain ⟨i, rfl⟩ : ∃ i, a = D.puncture i := by
      have h1 : 0 ≤ a.im := closure_minimal (fun z hz => (hM z hz).le)
        (isClosed_le continuous_const Complex.continuous_im) ha
      by_contra! h
      exact hap ⟨h1, h⟩
    have h1 : 𝓝[M] (D.puncture i : ℂ) ≤ 𝓝[upperHalf \ {(D.puncture i : ℂ)}] (D.puncture i : ℂ) :=
      nhdsWithin_mono _ fun z hz => ⟨(hM z hz).le, (hMp hz).2 i⟩
    rcases D.tendsto_norm_puncture i with h2 | ⟨h2, s, hs, h3⟩
    · obtain ⟨z, hz, hz'⟩ := (((h2.mono_left h1).eventually_ge_atTop r).and
        self_mem_nhdsWithin).exists
      exact ((hr z hz').not_ge hz).elim
    · exact ⟨⟨s, hs, h3.mono h1⟩, .inr (h2.mono_left h1)⟩

/-- A part of a disc with bounded covectors is bounded. -/
theorem isBounded_of_norm_lt (hM : ∀ z ∈ M, 0 < z.im) (hr : ∀ z ∈ M, ‖(D.toFun z).2‖ < r) :
    IsBounded M := by
  have h1 := D.tendsto_norm_infinity.eventually_ge_atTop r
  rw [eventually_inf_principal] at h1
  refine (isBounded_def.2 ?_ : IsBounded {z | z ∈ upperHalf ∧ ‖(D.toFun z).2‖ < r}).subset
    fun z hz => ⟨(hM z hz).le, hr z hz⟩
  filter_upwards [h1] with z hz h2
  exact h2.2.not_ge (hz h2.1)

/-- The area form of a part of a disc with bounded covectors is integrable. -/
theorem integrableOn_of_norm_lt (hMo : IsOpen M) (hM : ∀ z ∈ M, 0 < z.im)
    (hr : ∀ z ∈ M, ‖(D.toFun z).2‖ < r) :
    IntegrableOn (fun z => ‖(D.toFun z).2‖ * gradientSize upperHalf D.toFun z ^ 2) M := by
  have hMp := D.subset_puncturedHalf hM
  have h1 : ContinuousOn (fun z => ‖(D.toFun z).2‖ * gradientSize upperHalf D.toFun z ^ 2) M :=
    (D.isDisc.contDiffOn.continuousOn.snd.norm.mul (D.continuousOn_gradientSize.pow 2)).mono hMp
  have h2 : LocallyIntegrableOn (M.indicator fun z =>
      ‖(D.toFun z).2‖ * gradientSize upperHalf D.toFun z ^ 2) (closure M) := fun a ha => by
    obtain ⟨⟨s, hs, h⟩, -⟩ := D.exists_isBigO_of_mem_closure hM hr ha
    exact (Gluing.integrableAtFilter_indicator (l := 𝓝 a) ((aestronglyMeasurable_indicator_iff
      hMo.measurableSet).2 (h1.aestronglyMeasurable hMo.measurableSet)) h
        (Gluing.integrableAtFilter_norm_sub_rpow a hs)).filter_mono nhdsWithin_le_nhds
  exact ((h2.integrableOn_isCompact (D.isBounded_of_norm_lt hM hr).isCompact_closure).mono_set
    subset_closure).congr_fun (fun z hz => indicator_of_mem hz _) hMo.measurableSet

end Cobordism.Disc

end KnotContact

end
