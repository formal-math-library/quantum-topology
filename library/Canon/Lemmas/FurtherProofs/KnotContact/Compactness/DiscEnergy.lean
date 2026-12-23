/-
The energy of discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.EndDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.UniformLimits

/-!
# The energy of discs

The energy of a disc is the action of its cylinder at infinity less the actions at its punctures.

## Main results

* `KnotContact.Compactness.IsEndDisc.energyMeasure_univ`: the energy of a disc.
* `KnotContact.Compactness.IsSetting.exists_carrier`: compact parts carry the energy of a limit.
-/

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace KnotContact.Compactness

variable {ι κ : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {T : Target}
  {S D : Set ℂ} {w : ℂ → Phase} {b : κ → ℝ} {c : ι} {e : κ → ι}

theorem isOpen_forall_ne [Finite κ] (b : κ → ℝ) : IsOpen {z : ℂ | ∀ i, z ≠ b i} := by
  have : {z : ℂ | ∀ i, z ≠ b i} = (range fun i => (b i : ℂ))ᶜ := by
    ext z
    simp [eq_comm]
  rw [this]
  exact (finite_range _).isClosed.isOpen_compl

/-- The energy of a map on the parts of its domain, as a measure. -/
def Target.energyMeasure (T : Target) (S : Set ℂ) (u : ℂ → Phase) : Measure ℂ :=
  (volume.restrict S).withDensity fun z => ENNReal.ofReal (T.density S u z)

theorem Target.energyMeasure_apply (T : Target) (u : ℂ → Phase) (hD : MeasurableSet D) :
    T.energyMeasure S u D = T.energy S D u := by
  rw [energyMeasure, withDensity_apply _ hD, Measure.restrict_restrict hD, energy]

/-- A disc is a bounded curve off its punctures. -/
theorem IsEndDisc.isBoundedCurve (hw : IsEndDisc T L R V b c e w) :
    IsBoundedCurve T L R upperHalf {z | ∀ i, z ≠ b i} w := by
  obtain ⟨-, Z, e', hZ, -, hw⟩ := hw
  have h1 : {z : ℂ | ∀ i, z ≠ b i} = {z | ∀ a ∈ Z, z ≠ (a : ℂ)} := by
    ext z
    simp only [mem_ofPred_eq, ← Finset.mem_coe, ← hZ, forall_mem_range]
  exact h1 ▸ hw.toIsBoundedCurve

theorem volume_im_eq_zero : volume {z : ℂ | z.im = 0} = 0 :=
  Measure.addHaar_submodule volume (LinearMap.ker Complex.imLm) fun h => by
    have h1 : Complex.I ∈ LinearMap.ker Complex.imLm := h ▸ Submodule.mem_top
    simp at h1

/-- No energy lies on the real line. -/
theorem Target.energyMeasure_eq_of_forall (T : Target) (u : ℂ → Phase) {A B : Set ℂ}
    (h : ∀ z : ℂ, 0 < z.im → (z ∈ A ↔ z ∈ B)) :
    T.energyMeasure upperHalf u A = T.energyMeasure upperHalf u B := by
  have h1 : Measure.restrict volume upperHalf {z : ℂ | z.im = 0} = 0 :=
    le_zero_iff.1 ((Measure.restrict_apply_le _ _).trans volume_im_eq_zero.le)
  refine measure_congr (Filter.eventuallyEq_set.2 ?_)
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [compl_mem_ae_iff.2 h1, ae_restrict_mem isClosed_upperHalf.measurableSet]
    with z hz hz'
  exact h z (hz'.lt_of_ne' hz)

/-- The energy in affine coordinates, as a measure. -/
theorem Target.energyMeasure_comp_affine (h : IsFamily 𝒯) (hT : T ∈ 𝒯)
    (hw : IsCurve T.acs L upperHalf {z | 0 < z.im} w) {q t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    {B : Set ℂ} (hB : IsOpen B) :
    (T.scale s⁻¹).energyMeasure upperHalf (fun z => scaleFibre s (w (q + t * z))) B =
      T.energyMeasure upperHalf w {z | (z - q) / t ∈ B} := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hB' : IsOpen (B ∩ {z | 0 < z.im}) := hB.inter hw.isOpen
  have ho : IsOpen {z : ℂ | (z - q) / t ∈ B ∩ {z | 0 < z.im}} := hB'.preimage (by fun_prop)
  have h1 : (fun z : ℂ => q + t * z) ⁻¹' {z | (z - q) / t ∈ B ∩ {z | 0 < z.im}} =
      B ∩ {z | 0 < z.im} := by
    ext z
    rw [mem_preimage, mem_ofPred_eq, add_sub_cancel_left, mul_div_cancel_left₀ _ ht']
  have him : ∀ z : ℂ, 0 < ((z - q) / t).im ↔ 0 < z.im := fun z => by
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero,
      div_pos_iff_of_pos_right ht]
  rw [Target.energyMeasure_eq_of_forall _ _ (A := B) (B := B ∩ {z | 0 < z.im})
      fun z hz => (and_iff_left hz).symm,
    T.energyMeasure_eq_of_forall w (A := {z | (z - q) / t ∈ B})
      (B := {z | (z - q) / t ∈ B ∩ {z | 0 < z.im}}) fun z hz => (and_iff_left ((him z).2 hz)).symm,
    energyMeasure_apply _ _ hB'.measurableSet, energyMeasure_apply _ _ ho.measurableSet,
    ← energy_comp_affine h hT (hw.mono ho fun z hz => (him z).1 hz.2) ht q hs, h1]

/-- A disc is a curve on the open half plane. -/
theorem IsEndDisc.isCurve (hw : IsEndDisc T L R V b c e w) :
    IsCurve T.acs L upperHalf {z | 0 < z.im} w :=
  hw.isBoundedCurve.toIsCurve.mono (isOpen_lt continuous_const Complex.continuous_im)
    fun _ hz i hi => hz.ne' (hi ▸ Complex.ofReal_im (b i))

/-- **The energy of a disc** is the action at infinity less the actions at the punctures. -/
theorem IsEndDisc.energyMeasure_univ (hw : IsEndDisc T L R V b c e w) (h : IsSetting 𝒯 L R V)
    [Fintype κ] (hT : T ∈ 𝒯) : ∑ i, V.action (e i) ≤ V.action c ∧
      T.energyMeasure upperHalf w univ = ENNReal.ofReal (V.action c - ∑ i, V.action (e i)) := by
  obtain ⟨hb, Z, e', hZ, he, hw⟩ := hw
  rw [sum_eq_sum_of_range_eq hb hZ he]
  refine ⟨hw.sum_action_le h hT, ?_⟩
  have hst : Tendsto (fun m : ℕ => ((m : ℝ), 1 / ((m : ℝ) + 1))) atTop (atTop ×ˢ 𝓝[>] 0) :=
    tendsto_natCast_atTop_atTop.prodMk (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun m => by
        rw [mem_Ioi]
        positivity⟩)
  set D : ℕ → Set ℂ := fun m =>
    ball (0 : ℂ) m \ ⋃ a : Z, closedBall ((a : ℝ) : ℂ) (1 / ((m : ℝ) + 1)) with hD
  have hDm : Monotone D := fun m k hmk => sdiff_subset_sdiff (ball_subset_ball (Nat.cast_le.2 hmk))
    (iUnion_mono fun i => closedBall_subset_closedBall (Nat.one_div_le_one_div hmk))
  have hDU : ⋃ m, D m = {z | ∀ a ∈ Z, z ≠ (a : ℂ)} := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨m, -, hz⟩ a ha rfl
      exact hz (mem_iUnion.2 ⟨⟨a, ha⟩, mem_closedBall_self (by positivity)⟩)
    · intro hz
      have h1 := (eventually_all_finset Z).2 fun a ha =>
        tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
          (norm_pos_iff.2 (sub_ne_zero.2 (hz a ha)))
      obtain ⟨m, hm, hm'⟩ := (h1.and (tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖z‖)).exists
      refine ⟨m, mem_ball_zero_iff.2 hm', fun h => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact (hm i i.2).not_ge (mem_closedBall_iff_norm.1 hi)
  have hDo : ∀ m, MeasurableSet (D m) := fun m => isOpen_ball.measurableSet.diff
    (MeasurableSet.iUnion fun i => isClosed_closedBall.measurableSet)
  have h1 := tendsto_measure_iUnion_atTop (μ := T.energyMeasure upperHalf w) hDm
  rw [T.energyMeasure_eq_of_forall w (A := ⋃ m, D m) (B := univ) fun z hz => iff_of_true (hDU ▸
    fun a _ ha => hz.ne' (ha ▸ Complex.ofReal_im a)) (mem_univ z)] at h1
  refine tendsto_nhds_unique h1 (((ENNReal.continuous_ofReal.tendsto _).comp
    (hw.tendsto_energy.comp hst)).congr' ?_)
  filter_upwards [hst.eventually (hw.eventually_energy_eq h hT)] with m hm
  exact hm.2.symm.trans (T.energyMeasure_apply w (hDo m)).symm

variable {T : ℕ → Target} {T' : Target} {u : ℕ → ℂ → Phase}

/-- **Compact parts carry the energy.**  If curves converge to a disc in the open half plane, then
they have almost all its energy on some relatively compact part, for large `n`. -/
theorem IsSetting.exists_carrier (h : IsSetting 𝒯 L R V) [Fintype κ] (hT : ∀ n, T n ∈ 𝒯)
    (hT' : T' ∈ 𝒯) (hTT' : TendstoTarget T T') (hw : IsEndDisc T' L R V b c e w)
    (hu : ∀ z : ℂ, 0 < z.im → ∃ r > 0, ∀ᶠ n in atTop,
      IsCurve (T n).acs L upperHalf (ball z r) (u n))
    (hconv : TendstoLocallyUniformlyOn u w atTop {z | 0 < z.im}) {ε : ℝ} (hε : 0 < ε) :
    ∃ O K : Set ℂ, IsOpen O ∧ IsCompact K ∧ O ⊆ K ∧ K ⊆ {z | 0 < z.im} ∧ ∀ᶠ n in atTop,
      ENNReal.ofReal (V.action c - ∑ i, V.action (e i)) ≤
        (T n).energyMeasure upperHalf (u n) O + ENNReal.ofReal ε := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hF : T'.energy upperHalf {z : ℂ | 0 < z.im} w =
      ENNReal.ofReal (V.action c - ∑ i, V.action (e i)) := by
    rw [← (hw.energyMeasure_univ h hT').2, ← T'.energyMeasure_apply w ho.measurableSet]
    exact T'.energyMeasure_eq_of_forall w (by simp)
  rw [← hF]
  rcases eq_or_ne (T'.energy upperHalf {z : ℂ | 0 < z.im} w) 0 with h0 | h0
  · exact ⟨∅, ∅, isOpen_empty, isCompact_empty, le_rfl, empty_subset _, by simp [h0]⟩
  obtain ⟨-, Z, e', -, -, hw⟩ := hw
  have hsub : {z : ℂ | 0 < z.im} ∩ upperHalf ⊆ {z | ∀ a ∈ Z, z ≠ (a : ℂ)} ∩ upperHalf :=
    inter_subset_inter_left _ fun z hz a _ hza => by
      rw [hza] at hz
      exact (lt_irrefl _ hz.out).elim
  have hlim := h.isFamily.tendstoSmoothlyOn h.isLagrangianCone (Or.inr rfl) ho hT
    (fun z hz => hu z hz.1) (hw.contDiffOn.continuousOn.mono hsub) (hw.mapsTo.mono_left hsub)
    (hconv.mono inter_subset_left)
  obtain ⟨K, hKD, hK, hKE⟩ : ∃ K ⊆ {z : ℂ | 0 < z.im}, IsCompact K ∧ ∀ᶠ n in atTop,
      T'.energy upperHalf {z : ℂ | 0 < z.im} w - ENNReal.ofReal ε <
        (T n).energy upperHalf K (u n) := by
    by_contra! hcon
    have h1 := hlim.energy_le (hw.contDiffOn.mono hsub) (hw.mapsTo.mono_left hsub) ho
      (fun _ => uniqueDiffWithinAt_upper) isClosed_upperHalf hTT'
      (h.isFamily.contDiffOn_weight _ hT') (fun n => h.isFamily.contDiffOn_weight _ (hT n))
      (fun z hz => (hu z hz.1).imp fun r hr => ⟨hr.1, hr.2.mono fun n hn =>
        ⟨hn.contDiffOn, hn.mapsTo⟩⟩) hcon
    exact h1.not_gt (ENNReal.sub_lt_self (hF ▸ ENNReal.ofReal_ne_top) h0 (by simpa using hε))
  obtain ⟨K', hK', hKK', hK'D⟩ := exists_compact_between hK ho hKD
  refine ⟨interior K', K', isOpen_interior, hK', interior_subset, hK'D, hKE.mono fun n hn => ?_⟩
  refine tsub_le_iff_right.1 (hn.le.trans ?_)
  rw [(T n).energyMeasure_apply (u n) isOpen_interior.measurableSet]
  exact lintegral_mono_set (inter_subset_inter_left _ hKK')

/-- If disjoint sets carry all of a measure but a little, then there is little left. -/
theorem measure_le_of_carriers {α : Type*} [Fintype α] {μ : Measure ℂ} {B : Set ℂ} {S : α → Set ℂ}
    {m : α → ℝ≥0∞} {ε : ℝ≥0∞} (hS : ∀ i, MeasurableSet (S i))
    (hd : Pairwise fun i j => Disjoint (S i) (S j)) (hB : ∀ i, Disjoint B (S i))
    (hm : ∀ i, m i ≤ μ (S i) + ε) (hμ : μ univ ≤ ∑ i, m i) (hfin : μ univ ≠ ⊤) :
    μ B ≤ Fintype.card α * ε := by
  have h1 : μ B + ∑ i, μ (S i) ≤ Fintype.card α * ε + ∑ i, μ (S i) := by
    calc μ B + ∑ i, μ (S i) = μ (B ∪ ⋃ i, S i) := by
          rw [measure_union (disjoint_iUnion_right.2 hB) (MeasurableSet.iUnion hS),
            measure_iUnion hd hS, tsum_fintype]
      _ ≤ ∑ i, (μ (S i) + ε) := (measure_mono (subset_univ _)).trans
          (hμ.trans (Finset.sum_le_sum fun i _ => hm i))
      _ = Fintype.card α * ε + ∑ i, μ (S i) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_comm, Finset.card_univ]
  exact ENNReal.le_of_add_le_add_right (ENNReal.sum_ne_top.2 fun i _ =>
    ((measure_mono (subset_univ _)).trans_lt hfin.lt_top).ne) h1

end KnotContact.Compactness
