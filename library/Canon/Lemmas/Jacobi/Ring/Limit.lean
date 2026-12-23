/-
The limit of the configuration integrals of thin rings.
-/
import Canon.Lemmas.Jacobi.Ring.Regions
import Canon.Lemmas.MeasureTheory.TightConvergence

/-!
# The limit of the integrals on thin rings

As the distance tends to zero the configuration integral of a diagram without small loop tends to
the sum over the valid patterns of the integrals of their forms at distance zero.  Off the bad
configurations, whose integral is uniformly small, the configurations fall into the patterns; in
the coordinates of each the forms are bounded on compact sets and tight.

## Main results

* `Jacobi.ThinRing.tendsto_setIntegral_knotConfigurationDensity`: on a set of configurations.
* `Jacobi.ThinRing.tendsto_knotConfigurationIntegral`
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace Jacobi.ThinRing

open Convergence (Config)

variable {R : RingData} {t s : ℕ}

theorem knotConfigurationDomain_subset (D : Diagram (Fin t) (Fin s)) (ε : ℝ) :
    D.knotConfigurationDomain (ringCurve R ε) ⊆ tupleSet R t s ε :=
  fun _ hc => ⟨hc.1, hc.2.2⟩

namespace Pattern

variable {P : Pattern t s R.laps}

/-- The integral over the coordinates of a pattern is that over its configurations. -/
theorem setIntegral_domainAt (hP : P.Valid) (D : Diagram (Fin t) (Fin s)) {ε : ℝ} (hε : 0 < ε)
    {S : Set (Config t s)} (hS : MeasurableSet S) :
    ∫ y in P.domainAt D ε ∩ P.blowUp ε ⁻¹' S, P.density D ε y =
      ∫ c in D.knotConfigurationDomain (ringCurve R ε) ∩ P.region ε ∩ S,
        D.knotConfigurationDensity D.edgeTails (ringCurve R ε) c := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Config t s)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  choose Φ' hΦ hdet hden using exists_hasFDerivAt_blowUp hP D hε
  have himg : P.blowUp ε '' (P.domainAt D ε ∩ P.blowUp ε ⁻¹' S) =
      D.knotConfigurationDomain (ringCurve R ε) ∩ P.region ε ∩ S := by
    rw [domainAt, ← preimage_inter]
    exact image_preimage_eq _ (blowUp_surjective hP hε.ne')
  rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume
    ((measurableSet_domainAt hP D ε).inter (hS.preimage (continuous_blowUp hP ε).measurable))
    (fun y _ => (hΦ y).hasFDerivWithinAt)
    (blowUp_injective hP hε.ne').injOn]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    simp only [smul_eq_mul, abs_of_pos (hdet y), hden])

/-- The absolute integral over a set of coordinates is at most that over the configurations. -/
theorem setLIntegral_le_of_mapsTo (hP : P.Valid) (D : Diagram (Fin t) (Fin s)) {ε : ℝ}
    (hε : 0 < ε) {A B : Set (Config t s)} (hA : MeasurableSet A) (h : MapsTo (P.blowUp ε) A B) :
    ∫⁻ y in A, ‖P.density D ε y‖ₑ ≤
      ∫⁻ c in B, ‖D.knotConfigurationDensity D.edgeTails (ringCurve R ε) c‖ₑ := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Config t s)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  choose Φ' hΦ hdet hden using exists_hasFDerivAt_blowUp hP D hε
  refine le_trans (le_of_eq ?_) (lintegral_mono_set h.image_subset)
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA
    (fun y _ => (hΦ y).hasFDerivWithinAt) (blowUp_injective hP hε.ne').injOn]
  exact lintegral_congr fun y => by
    rw [← hden y, enorm_mul, Real.enorm_eq_ofReal_abs]

theorem measurable_density (hP : P.Valid) (D : Diagram (Fin t) (Fin s)) {ε : ℝ} (hε : 0 < ε) :
    Measurable (P.density D ε) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Config t s)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have e : P.density D ε = fun y => (fderiv ℝ (P.blowUp ε) y).det *
      D.knotConfigurationDensity D.edgeTails (ringCurve R ε) (P.blowUp ε y) := funext fun y => by
    obtain ⟨Φ', hΦ, -, hden⟩ := exists_hasFDerivAt_blowUp hP D hε y
    rw [hΦ.fderiv, hden]
  rw [e]
  exact (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ _)).mul
    ((Convergence.measurable_density (contDiff_ringCurve R ε) D _).comp
      (continuous_blowUp hP ε).measurable)

/-- On the coordinates allowed at `ε = 0` the functions of the edges do not vanish. -/
theorem edgeValue_ne_zero (D : Diagram (Fin t) (Fin s)) (hD : D.IsLoopFree) {y : Config t s}
    (hy : y ∈ P.limitDomain) (h : HalfEdge (Fin t) (Fin s)) : P.edgeValue D 0 y h ≠ 0 := by
  have h1 := hy.2.2 _ _ (hD h)
  unfold edgeValue
  split_ifs at h1 ⊢ with e
  · exact sub_ne_zero.2 h1
  · simpa using sub_ne_zero.2 h1

end Pattern

theorem eventually_small {δ M : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ M * ε ≤ √ε ∧ 2 * √ε < δ := by
  have hsq : Tendsto (fun ε : ℝ => √ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    (show Tendsto (fun ε => M * √ε) (𝓝[>] 0) (𝓝 0) by simpa using hsq.const_mul M
      ).eventually_le_const one_pos,
    hsq.eventually_lt_const (half_pos hδ)] with ε hε h1 h2
  refine ⟨hε, ?_, by linarith⟩
  calc M * ε = M * √ε * √ε := by rw [mul_assoc, Real.mul_self_sqrt (le_of_lt hε)]
    _ ≤ 1 * √ε := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg ε)
    _ = √ε := one_mul _

/-- The integrals of the forms of a valid pattern over the coordinates of a set of configurations
tend to that at distance zero over the set of the coordinates that lie in it for small distances. -/
theorem Pattern.tendsto_setIntegral {P : Pattern t s R.laps} (hP : P.Valid)
    (D : Diagram (Fin t) (Fin s)) (hD : D.IsLoopFree) {S S₀ : Set (Config t s)}
    (hS : MeasurableSet S)
    (hS₀ : ∀ᵐ y : Config t s, ∀ᶠ ε in 𝓝[>] (0 : ℝ), (P.blowUp ε y ∈ S ↔ y ∈ S₀)) :
    IntegrableOn (P.density D 0) (P.limitDomain ∩ S₀) ∧
      Tendsto (fun ε => ∫ y in P.domainAt D ε ∩ P.blowUp ε ⁻¹' S, P.density D ε y) (𝓝[>] 0)
        (𝓝 (∫ y in P.limitDomain ∩ S₀, P.density D 0 y)) := by
  classical
  obtain ⟨C, ε₀, hε₀, -, hbad⟩ :=
    exists_uniform_bounds R D hD (Invariance.isEdgeDirection_edgeTails D)
  -- the forms cut off outside their coordinates
  set f : ℝ → Config t s → ℝ := fun ε =>
    if 0 < ε then (P.domainAt D ε ∩ P.blowUp ε ⁻¹' S).indicator (P.density D ε) else 0 with hf
  have hae : ∀ᵐ y : Config t s, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (y ∈ P.domainAt D ε ∩ P.blowUp ε ⁻¹' S ↔ y ∈ P.limitDomain ∩ S₀) := by
    filter_upwards [Pattern.ae_eventually_mem_domainAt_iff hP D, hS₀] with y h1 h2
    exact (h1.and h2).mono fun ε h => and_congr h.1 h.2
  have hMS : ∀ ε, MeasurableSet (P.domainAt D ε ∩ P.blowUp ε ⁻¹' S) := fun ε =>
    (Pattern.measurableSet_domainAt hP D ε).inter
      (hS.preimage (Pattern.continuous_blowUp hP ε).measurable)
  have hlim : ∀ᵐ y : Config t s, Tendsto (fun ε => f ε y) (𝓝[>] 0)
      (𝓝 ((P.limitDomain ∩ S₀).indicator (P.density D 0) y)) := by
    filter_upwards [hae] with y hy
    by_cases hyL : y ∈ P.limitDomain ∩ S₀
    · rw [indicator_of_mem hyL]
      have hc : Tendsto (fun ε => P.density D ε y) (𝓝[>] 0) (𝓝 (P.density D 0 y)) := by
        have hU : {x : ℝ × Config t s | ∀ h, P.edgeValue D x.1 x.2 h ≠ 0} ∈ 𝓝 (0, y) := by
          refine IsOpen.mem_nhds ?_ (Pattern.edgeValue_ne_zero D hD hyL.1)
          simp only [ofPred_forall]
          exact isOpen_iInter_of_finite fun h =>
            isOpen_ne_fun (Pattern.contDiff_edgeValue P D h).continuous continuous_const
        exact (((Pattern.continuousOn_density P D).continuousAt hU).tendsto.comp
          ((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) ((0 : ℝ), y) rfl)).mono_left
            nhdsWithin_le_nhds
      refine hc.congr' ?_
      filter_upwards [hy, self_mem_nhdsWithin] with ε h hε
      simp [hf, show (0 : ℝ) < ε from hε, h.2 hyL]
    · rw [indicator_of_notMem hyL]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hy, self_mem_nhdsWithin] with ε h hε
      simp only [hf, if_pos (show (0 : ℝ) < ε from hε)]
      exact (indicator_of_notMem (fun h' => hyL (h.1 h')) _).symm
  have hm : ∀ ε, AEStronglyMeasurable (f ε) := fun ε => by
    by_cases hε : 0 < ε
    · simp only [hf, if_pos hε]
      exact ((Pattern.measurable_density hP D hε).indicator (hMS ε)).aestronglyMeasurable
    · simp only [hf, if_neg hε]
      exact aestronglyMeasurable_zero
  have htight : ∀ r : ℝ, 0 < r → ∃ K : Set (Config t s), MeasurableSet K ∧ volume K < ⊤ ∧
      ∃ B : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ y ∈ K, ‖f ε y‖ ≤ B) ∧
        ∫⁻ y in Kᶜ, ‖f ε y‖ₑ ≤ ENNReal.ofReal r := by
    intro r hr
    obtain ⟨δ, M₀, hδ, hbad⟩ := hbad r hr
    obtain ⟨B, b, ε₁, hb, hε₁, hpre⟩ :=
      Pattern.exists_preimage_bounds hP D hD hδ (le_max_right M₀ 1)
    have hU : {ε : ℝ | ∀ y ∈ Metric.closedBall (0 : Config t s) B, ∀ h,
        dist (P.edgeValue D ε y h) (P.edgeValue D 0 y h) < b / 3} ∈ 𝓝 0 := by
      refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun y _ =>
        eventually_all.2 fun h => ?_
      have hc : Continuous fun x : ℝ × Config t s =>
          dist (P.edgeValue D x.1 x.2 h) (P.edgeValue D 0 x.2 h) := by
        have h := (Pattern.contDiff_edgeValue P D h).continuous
        exact h.dist (h.comp (continuous_const.prodMk continuous_snd))
      exact (hc.tendsto' (0, y) 0 (dist_self _)).eventually_lt_const (by linarith)
    set K : Set (Config t s) :=
      Metric.closedBall 0 B ∩ {y | ∀ h, 2 * b / 3 ≤ ‖P.edgeValue D 0 y h‖} with hK
    have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right (by
      simp only [ofPred_forall]
      exact isClosed_iInter fun h => isClosed_le continuous_const
        ((Pattern.contDiff_edgeValue P D h).continuous.comp
          (continuous_const.prodMk continuous_id)).norm)
    set K' : Set (ℝ × Config t s) :=
      (Icc 0 1 ×ˢ K) ∩ {x | ∀ h, b / 3 ≤ ‖P.edgeValue D x.1 x.2 h‖} with hK'
    have hK'c : IsCompact K' := (isCompact_Icc.prod hKc).inter_right (by
      simp only [ofPred_forall]
      exact isClosed_iInter fun h => isClosed_le continuous_const
        (Pattern.contDiff_edgeValue P D h).continuous.norm)
    obtain ⟨B', hB'⟩ := hK'c.exists_bound_of_continuousOn
      ((Pattern.continuousOn_density P D).mono fun x hx h e => by
        have := hx.2 h
        rw [e, norm_zero] at this
        linarith)
    refine ⟨K, hKc.measurableSet, hKc.measure_lt_top, max B' 0, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hU,
      nhdsWithin_le_nhds (Iic_mem_nhds (lt_min (lt_min hε₀ hε₁) one_pos)),
      eventually_small (δ := δ) (M := max M₀ 1) hδ] with ε hε hU hle hsmall
    have hε : (0 : ℝ) < ε := hε
    simp only [mem_Iic, le_min_iff] at hle
    have hnear : ∀ y ∈ Metric.closedBall (0 : Config t s) B, ∀ h,
        |‖P.edgeValue D ε y h‖ - ‖P.edgeValue D 0 y h‖| < b / 3 := fun y hy h => by
      refine (abs_norm_sub_norm_le _ _).trans_lt ?_
      rw [← dist_eq_norm]
      exact hU y hy h
    refine ⟨fun y hy => ?_, ?_⟩
    · simp only [hf, if_pos hε]
      refine (norm_indicator_le_norm_self _ y).trans ((hB' (ε, y) ⟨⟨⟨hε.le, hle.2⟩, hy⟩,
        fun h => ?_⟩).trans (le_max_left _ _))
      linarith [hy.2 h, (abs_lt.1 (hnear y hy.1 h)).1]
    · simp only [hf, if_pos hε, enorm_indicator_eq_indicator_enorm]
      rw [setLIntegral_indicator (hMS ε)]
      refine (Pattern.setLIntegral_le_of_mapsTo hP D hε
        ((hMS ε).inter hKc.measurableSet.compl) ?_).trans
        (hbad δ (max M₀ 1) hδ le_rfl (le_max_left _ _) ε hε hle.1.1)
      intro y hy
      refine ⟨knotConfigurationDomain_subset D ε hy.1.1.1, by_contra fun hgood => hy.2 ?_⟩
      obtain ⟨h1, h2⟩ := hpre ε hε hle.1.2 y hy.1.1 hgood
      refine ⟨mem_closedBall_zero_iff.2 h1, fun h => ?_⟩
      linarith [h2 h, (abs_lt.1 (hnear y (mem_closedBall_zero_iff.2 h1) h)).2]
  obtain ⟨hint, htend⟩ := integrable_and_tendsto_integral_of_tight hm hlim htight
  have hnull : NullMeasurableSet (P.limitDomain ∩ S₀) :=
    nullMeasurableSet_of_tendsto_indicator (𝓝[>] (0 : ℝ))
      (fun ε => (hMS ε).nullMeasurableSet) hae
  refine ⟨hint.integrableOn.congr_fun_ae ?_, ?_⟩
  · filter_upwards [ae_restrict_mem₀ hnull] with y hy using indicator_of_mem hy _
  rw [integral_indicator₀ hnull] at htend
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [hf, if_pos (show (0 : ℝ) < ε from hε)]
  exact integral_indicator (hMS ε)

/-- **The limit of the integrals over a set of configurations.**  A set that almost every choice
of the coordinates of every pattern enters or leaves for small distances gives in the limit the
sum over the patterns of the integrals over the coordinates that enter it. -/
theorem tendsto_setIntegral_knotConfigurationDensity (R : RingData) {t s : ℕ}
    (D : Diagram (Fin t) (Fin s)) (hD : D.IsLoopFree) {S : Set (Config t s)}
    (hS : MeasurableSet S) (S₀ : Pattern t s R.laps → Set (Config t s))
    (hS₀ : ∀ P : Pattern t s R.laps, P.Valid →
      ∀ᵐ y : Config t s, ∀ᶠ ε in 𝓝[>] (0 : ℝ), (P.blowUp ε y ∈ S ↔ y ∈ S₀ P)) :
    Tendsto (fun ε => ∫ c in D.knotConfigurationDomain (ringCurve R ε) ∩ S,
        D.knotConfigurationDensity D.edgeTails (ringCurve R ε) c) (𝓝[>] 0)
      (𝓝 (∑ᶠ P ∈ {P : Pattern t s R.laps | P.Valid},
        ∫ y in P.limitDomain ∩ S₀ P, P.density D 0 y)) := by
  classical
  obtain ⟨C, ε₀, hε₀, hC, hbad⟩ :=
    exists_uniform_bounds R D hD (Invariance.isEdgeDirection_edgeTails D)
  set V := (toFinite {P : Pattern t s R.laps | P.Valid}).toFinset with hV
  have hmem : ∀ {P : Pattern t s R.laps}, P ∈ V ↔ P.Valid := fun {P} => by simp [hV]
  rw [finsum_mem_eq_finite_toFinset_sum _ (toFinite _)]
  have hsum : Tendsto (fun ε => ∑ P ∈ V, ∫ y in P.domainAt D ε ∩ P.blowUp ε ⁻¹' S,
      P.density D ε y) (𝓝[>] 0) (𝓝 (∑ P ∈ V, ∫ y in P.limitDomain ∩ S₀ P, P.density D 0 y)) :=
    tendsto_finsetSum _ fun P hP =>
      (Pattern.tendsto_setIntegral (hmem.1 hP) D hD hS (hS₀ P (hmem.1 hP))).2
  -- the configurations without a pattern carry little
  have hdiff : Tendsto (fun ε => (∫ c in D.knotConfigurationDomain (ringCurve R ε) ∩ S,
        D.knotConfigurationDensity D.edgeTails (ringCurve R ε) c) -
      ∑ P ∈ V, ∫ y in P.domainAt D ε ∩ P.blowUp ε ⁻¹' S, P.density D ε y)
      (𝓝[>] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun e he => ?_
    obtain ⟨δ, M, hδ, hb⟩ := hbad (e / 2) (half_pos he)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hε₀),
      eventually_small (δ := δ) (M := M) hδ] with ε hε hle hsmall
    have hε : (0 : ℝ) < ε := hε
    set dom := D.knotConfigurationDomain (ringCurve R ε) with hdom
    set g := D.knotConfigurationDensity D.edgeTails (ringCurve R ε)
    set U := ⋃ P ∈ V, dom ∩ P.region ε ∩ S with hUdef
    have hdm : MeasurableSet dom :=
      Universality.measurableSet_domain D (contDiff_ringCurve R ε).continuous
    have hpm : ∀ P : Pattern t s R.laps, MeasurableSet (dom ∩ P.region ε ∩ S) := fun P =>
      (hdm.inter (Pattern.measurableSet_region P ε)).inter hS
    have hUm : MeasurableSet U := V.measurableSet_biUnion fun P _ => hpm P
    have hgi : IntegrableOn g (dom ∩ S) :=
      ⟨(Convergence.measurable_density (contDiff_ringCurve R ε) D _).aestronglyMeasurable,
        ((lintegral_mono_set (inter_subset_left.trans (knotConfigurationDomain_subset D ε))).trans
          (hC ε hε hle)).trans_lt ENNReal.ofReal_lt_top⟩
    have hUsub : U ⊆ dom ∩ S := iUnion₂_subset fun P _ c hc => ⟨hc.1.1, hc.2⟩
    have hU : ∑ P ∈ V, ∫ y in P.domainAt D ε ∩ P.blowUp ε ⁻¹' S, P.density D ε y =
        ∫ c in U, g c := by
      rw [hUdef, integral_biUnion_finset V fun P _ => hpm P]
      · exact Finset.sum_congr rfl fun P hP =>
          Pattern.setIntegral_domainAt (hmem.1 hP) D hε hS
      · intro P hP Q hQ hne
        exact disjoint_left.2 fun c hcP hcQ =>
          hne (Pattern.eq_of_mem_region (hmem.1 hP) (hmem.1 hQ) hcP.1.2 hcQ.1.2)
      · exact fun P _ => hgi.mono_set fun c hc => ⟨hc.1.1, hc.2⟩
    have hrest : (dom ∩ S) \ U ⊆ tupleSet R t s ε ∩ badSet R t s ε δ M := fun c hc => by
      refine ⟨knotConfigurationDomain_subset D ε hc.1.1, by_contra fun hgood => hc.2 ?_⟩
      obtain ⟨P, hP, hcP⟩ := Pattern.exists_region hsmall.2.1 hsmall.2.2 hc.1.1.1 hgood
      exact mem_biUnion (hmem.2 hP) ⟨⟨hc.1.1, hcP⟩, hc.1.2⟩
    have hval : ∫ c in dom ∩ S, g c = (∫ c in U, g c) + ∫ c in (dom ∩ S) \ U, g c := by
      rw [← setIntegral_union disjoint_sdiff_right ((hdm.inter hS).diff hUm)
        (hgi.mono_set hUsub) (hgi.mono_set sdiff_subset), union_sdiff_cancel hUsub]
    rw [dist_zero_right, hU, hval, add_sub_cancel_left]
    refine lt_of_le_of_lt ((ENNReal.ofReal_le_ofReal_iff (half_pos he).le).1
      ((ofReal_norm _).trans_le ((enorm_integral_le_lintegral_enorm _).trans
        ((lintegral_mono_set hrest).trans (hb δ M hδ le_rfl le_rfl ε hε hle))))) (half_lt_self he)
  have h := hsum.add hdiff
  rw [add_zero] at h
  exact h.congr fun ε => by ring

/-- **The limit of the integrals on thin rings.** -/
theorem tendsto_knotConfigurationIntegral (R : RingData) {t s : ℕ}
    (D : Diagram (Fin t) (Fin s)) (hD : D.IsLoopFree) :
    (∀ P : Pattern t s R.laps, P.Valid → IntegrableOn (P.density D 0) P.limitDomain) ∧
    Tendsto (fun ε => D.knotConfigurationIntegral (ringCurve R ε)) (𝓝[>] 0)
      (𝓝 (∑ᶠ P ∈ {P : Pattern t s R.laps | P.Valid},
        ∫ y in P.limitDomain, P.density D 0 y)) := by
  have huniv : ∀ P : Pattern t s R.laps,
      ∀ᵐ y : Config t s, ∀ᶠ ε in 𝓝[>] (0 : ℝ), (P.blowUp ε y ∈ (univ : Set (Config t s)) ↔
        y ∈ (univ : Set (Config t s))) :=
    fun P => Eventually.of_forall fun y => Eventually.of_forall fun ε => Iff.rfl
  refine ⟨fun P hP => ?_, ?_⟩
  · simpa using (Pattern.tendsto_setIntegral hP D hD MeasurableSet.univ (huniv P)).1
  · simpa [Diagram.knotConfigurationIntegral] using
      tendsto_setIntegral_knotConfigurationDensity R D hD MeasurableSet.univ
        (fun _ => univ) fun P _ => huniv P

end Jacobi.ThinRing

end
