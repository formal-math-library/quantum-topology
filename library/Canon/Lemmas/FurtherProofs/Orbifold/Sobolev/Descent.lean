/-
Sections over orbifolds which are of class `L²_1` on the manifold over the orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Jets
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Local
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Push
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Jets
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Push

/-!
# Descent of sections of class `L²_1`

The sum over the fibres of a section of class `L²_1` on the manifold over an orbifold, with support
in a small compact set, is of class `L²_1` on the orbifold.  So a section is of class `L²_1` on
compact sets if it is so on the manifold.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_jet_sum`: sums over the fibres.
* `FurtherProofs.Orbifold.MetricBundle.exists_jet_smul_of_cover`: descent.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [T2Space X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {W : Set (Cover I X)} {a : Finset (Move I X)}

omit [T2Space X] in
/-- A part of a pair which is a sum over the fibres. -/
private theorem norm_le_of_sum {Z : Type*} [NormedAddCommGroup Z] (hW : IsUniformized W a)
    {P : Lp Z 2 T.volume} {L : Lp Z 2 T.cover.volume} {f : X → Z} {w : Cover I X → Z}
    (hP : P =ᵐ[T.volume] f) (hL : L =ᵐ[T.cover.volume] w) (h0 : ∀ x ∉ proj '' W, f x = 0)
    (h : ∀ u ∈ W, u ∈ regular → f (proj u) = ∑ m ∈ a, w (move m u)) :
    ‖P‖ ≤ a.card * ‖L‖ := by
  have h1 : eLpNorm f 2 T.volume ≤ a.card * eLpNorm w 2 T.cover.volume := by
    refine (MetricFrame.eLpNorm_le_of_sum hW ((Lp.aestronglyMeasurable P).congr hP)
      ((Lp.aestronglyMeasurable L).congr hL).restrict one_le_two ?_ h0).trans
        (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
    filter_upwards [ae_restrict_mem hW.isOpen.measurableSet,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular)]
      with u hu hu' using h u hu (not_not.1 hu')
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hP, eLpNorm_congr_ae hL]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ?_) h1).trans_eq
    (by simp)
  rw [← eLpNorm_congr_ae hL]
  exact Lp.eLpNorm_ne_top L

omit [T2Space X] in
/-- The sums over the fibres of smooth sections are bounded by these, in `L²_1`. -/
private theorem norm_jet_le (hW : IsUniformized W a) {P : F.jets} {L : F.cover.jets} {f : X → V}
    {w : Cover I X → V} (hP : F.IsJet P.1 f) (hL : F.cover.IsJet L.1 w)
    (h0 : tsupport f ⊆ proj '' W) (h : ∀ u ∈ W, u ∈ regular → f (proj u) = ∑ m ∈ a, w (move m u) ∧
      ∀ i, F.deriv i f (proj u) = ∑ m ∈ a, F.cover.deriv i w (move m u)) :
    ‖P‖ ≤ a.card * ‖L‖ := by
  have h1 : ‖P.1.fst‖ ≤ a.card * ‖L.1.fst‖ := norm_le_of_sum hW hP.fst_ae_eq hL.fst_ae_eq
    (fun x hx => image_eq_zero_of_notMem_tsupport fun hx' => hx (h0 hx'))
    fun u hu hu' => (h u hu hu').1
  have h2 : ‖P.1.snd‖ ≤ a.card * ‖L.1.snd‖ := norm_le_of_sum hW hP.snd_ae_eq hL.snd_ae_eq
    (fun x hx => gradient_eq_zero_of_notMem_tsupport fun hx' => hx (h0 hx')) fun u hu hu' => by
      ext i
      rw [gradient_apply, (h u hu hu').2 i, WithLp.ofLp_sum, Finset.sum_apply]
      rfl
  have h3 : ‖P‖ ^ 2 = ‖P.1.fst‖ ^ 2 + ‖P.1.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 P.1
  have h4 : ‖L‖ ^ 2 = ‖L.1.fst‖ ^ 2 + ‖L.1.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 L.1
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, h3, h4, mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) h2 2)

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- What holds almost everywhere holds at the images under the moves of a uniformised set. -/
private theorem ae_move (hW : IsUniformized W a) {p : Cover I X → Prop}
    (h : ∀ᵐ u ∂T.cover.volume, p u) :
    ∀ᵐ u ∂T.cover.volume.restrict W, ∀ m ∈ a, p (move m u) := by
  refine (Finset.eventually_all a).2 fun m hm => ?_
  refine ae_of_ae_map (((move m).continuousOn.mono (hW.subset_source hm)).aemeasurable
    hW.isOpen.measurableSet) (ae_mono (T.map_move_restrict hW hm).le (ae_restrict_of_ae h))

/-- **Sums over the fibres** of sections of class `L²_1` with small support. -/
theorem exists_jet_sum (hW : IsUniformized W a) {K : Set (Cover I X)} (hK : IsCompact K)
    (hKW : K ⊆ W) {J : F.cover.jets} (hJ : J ∈ F.cover.supportedJets K) :
    ∃ P : F.jets, (∀ᵐ u ∂T.cover.volume.restrict W,
      F.jetValue P (proj u) = ∑ m ∈ a, F.cover.jetValue J (move m u)) ∧
        ∀ᵐ x ∂T.volume, x ∉ proj '' W → F.jetValue P x = 0 := by
  obtain ⟨L, w, hw, hwc, hwW, hlim⟩ :=
    InstantonKnot.MetricBundle.exists_seq_isJet_tendsto hW.isOpen hK hKW hJ
  choose f hf hfs h using fun k => F.exists_push hW (hw k).isSmooth (hwc k) (hwW k)
  have hfK (k : ℕ) : tsupport (f k) ⊆ proj '' tsupport (w k) :=
    closure_minimal ((hfs k).trans (image_mono (subset_tsupport _)))
      ((hwc k).isCompact.image continuous_proj).isClosed
  have hfW (k : ℕ) : tsupport (f k) ⊆ proj '' W := (hfK k).trans (image_mono (hwW k))
  have hfc (k : ℕ) : HasCompactSupport (f k) :=
    ((hwc k).isCompact.image continuous_proj).of_isClosed_subset (isClosed_tsupport _) (hfK k)
  choose P hP using fun k => (hf k).exists_isJet (hfc k)
  have h1 (k l : ℕ) : ‖P k - P l‖ ≤ a.card * ‖L k - L l‖ := by
    refine norm_jet_le hW ((hP k).sub (hP l)) ((hw k).sub (hw l)) ?_
      fun u hu hu' => ⟨?_, fun i => ?_⟩
    · exact (tsupport_sub _ _).trans (union_subset (hfW k) (hfW l))
    · rw [(h k u hu hu').1, (h l u hu hu').1, ← Finset.sum_sub_distrib]
    · rw [deriv_sub ((hf k).isDiffAt _) ((hf l).isDiffAt _), (h k u hu hu').2, (h l u hu hu').2,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => (InstantonKnot.MetricBundle.deriv_sub
        ((hw k).isSmooth.isDiffAt _) ((hw l).isSmooth.isDiffAt _)).symm
  have h2 : CauchySeq P := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (ε / (a.card + 1)) (by positivity)
    refine ⟨N, fun k hk l hl => ?_⟩
    have h3 := hN k hk l hl
    rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at h3
    rw [dist_eq_norm]
    exact (h1 k l).trans_lt (by linarith [norm_nonneg (L k - L l)])
  obtain ⟨Q, hQ⟩ := cauchySeq_tendsto_of_complete h2
  -- the values converge almost everywhere along a subsequence
  obtain ⟨φ, hφ, h3⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((F.jetValue.continuous.tendsto Q).comp hQ)).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, h4⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((F.cover.jetValue.continuous.tendsto J).comp hlim).comp
      hφ.tendsto_atTop)).exists_seq_tendsto_ae
  have h5 : ∀ᵐ x ∂T.volume, Tendsto (fun i => f (φ (ψ i)) x) atTop (𝓝 (F.jetValue Q x)) := by
    filter_upwards [h3, ae_all_iff.2 fun k => (hP k).fst_ae_eq] with x hx hx'
    exact (hx.comp hψ.tendsto_atTop).congr fun i => hx' _
  have h6 : ∀ᵐ u ∂T.cover.volume,
      Tendsto (fun i => w (φ (ψ i)) u) atTop (𝓝 (F.cover.jetValue J u)) := by
    filter_upwards [h4, ae_all_iff.2 fun k => (hw k).fst_ae_eq] with u hu hu'
    exact hu.congr fun i => hu' _
  refine ⟨Q, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae (T.ae_volume_iff.1 h5), ae_move hW h6,
      ae_restrict_mem hW.isOpen.measurableSet,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular)]
      with u hu hu' huW hur
    exact tendsto_nhds_unique hu ((tendsto_finsetSum _ fun m hm => hu' m hm).congr fun i =>
      ((h _ u huW (not_not.1 hur)).1).symm)
  · filter_upwards [h5] with x hx hxW
    exact tendsto_nhds_unique hx (tendsto_const_nhds.congr fun i =>
      (image_eq_zero_of_notMem_tsupport fun hx' => hxW (hfW _ hx')).symm)

omit [T2Space X] [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
/-- Sections are equal over the image of a uniformised set if they are so on the set. -/
private theorem ae_eq_of_comp_proj (hW : IsUniformized W a) {g h : X → V}
    (hg : AEStronglyMeasurable g T.volume) (hh : AEStronglyMeasurable h T.volume)
    (hgh : ∀ᵐ u ∂T.cover.volume.restrict W, g (proj u) = h (proj u)) :
    ∀ᵐ x ∂T.volume, x ∈ proj '' W → g x = h x := by
  have h1 := T.eLpNorm_indicator_comp_proj hW (hg.sub hh) ∞
  have h2 : (g - h) ∘ proj =ᵐ[T.cover.volume.restrict W] 0 := hgh.mono fun u hu => sub_eq_zero.2 hu
  rw [ENNReal.div_top, ENNReal.toReal_zero, ENNReal.rpow_zero, one_smul,
    eLpNorm_indicator_eq_eLpNorm_restrict hW.isOpen.measurableSet, eLpNorm_congr_ae h2,
    eLpNorm_zero, eq_comm, eLpNorm_eq_zero_iff (hg.sub hh).restrict ENNReal.top_ne_zero,
    EventuallyEq, ae_restrict_iff' (isOpenMap_proj W hW.isOpen).measurableSet] at h1
  exact h1.mono fun x hx hx' => sub_eq_zero.1 (hx hx')

/-- A section whose product with a function of small support is of class `L²_1` on the manifold. -/
private theorem exists_jet_of_isUniformized (hW : IsUniformized W a) {f : X → V}
    (hf : AEStronglyMeasurable f T.volume)
    (h : ∀ χ : Cover I X → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ → HasCompactSupport χ →
      ∃ J : F.cover.jets, F.cover.jetValue J =ᵐ[T.cover.volume] fun y => χ y • f (proj y))
    {θ : X → ℝ} (hθ : IsSmoothFunction I θ) (hc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ proj '' W) : ∃ P : F.jets, F.jetValue P =ᵐ[T.volume] fun x => θ x • f x := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := Cover I X)
  set χ : Cover I X → ℝ := W.indicator (θ ∘ proj) with hχ
  have h1 : ContMDiff I 𝓘(ℝ) ∞ χ := InstantonKnot.MetricBundle.isSmooth_trivial.1
    ((isSmooth_trivial (T := T).2 hθ).indicator_comp_proj hc hW hs)
  have h2 : HasCompactSupport χ := hW.hasCompactSupport_indicator_comp_proj hc hs
  have h3 : tsupport χ ⊆ W :=
    (hW.tsupport_indicator_comp_proj_subset hc hs).trans inter_subset_left
  obtain ⟨L, hL, hKL, hLW⟩ := exists_compact_between h2 hW.isOpen h3
  obtain ⟨η, hη1, hη0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    (isClosed_tsupport χ) hKL
  have hη := InstantonKnot.MetricBundle.isBoundedCutoff_of_hasCompactSupport T.cover η.contMDiff
    (HasCompactSupport.intro hL hη0)
  obtain ⟨L', hL', hLL', hL'W⟩ := exists_compact_between hL hW.isOpen hLW
  obtain ⟨J, hJ⟩ := h χ h1 h2
  obtain ⟨P, hP, hP0⟩ := exists_jet_sum hW hL' hL'W
    (InstantonKnot.MetricBundle.jetSmul_mem_supportedJets hη (S := L') (fun y hy => by
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun hy' => hy (interior_subset (hLL' hy'))]
        with z hz using hη0 z hz) J)
  have h4 : ∀ᵐ u ∂T.cover.volume.restrict W,
      F.jetValue P (proj u) = (a.card : ℝ) • θ (proj u) • f (proj u) := by
    filter_upwards [hP, ae_move hW hJ,
      ae_move hW (InstantonKnot.MetricBundle.coeFn_jetValue_jetSmul hη J),
      ae_restrict_mem hW.isOpen.measurableSet] with u hu hu1 hu2 huW
    rw [hu, Nat.cast_smul_eq_nsmul]
    refine Finset.sum_eq_card_nsmul fun m hm => ?_
    rw [hu2 m hm, hu1 m hm, hχ, indicator_of_mem (hW.mapsTo hm huW), Function.comp_apply,
      proj_move m (hW.subset_source hm huW)]
    by_cases h5 : θ (proj u) = 0
    · rw [h5, zero_smul, smul_zero]
    · rw [hη1.self_of_nhdsSet _ (subset_tsupport _ ?_), one_smul]
      rwa [Function.mem_support, hχ, indicator_of_mem (hW.mapsTo hm huW), Function.comp_apply,
        proj_move m (hW.subset_source hm huW)]
  have h5 := ae_eq_of_comp_proj hW (Lp.aestronglyMeasurable _)
    ((hθ.continuous.aestronglyMeasurable.smul hf).const_smul (a.card : ℝ)) h4
  refine ⟨(a.card : ℝ)⁻¹ • P, ?_⟩
  filter_upwards [h5, hP0, Lp.coeFn_smul (a.card : ℝ)⁻¹ (F.jetValue P)] with x h6 h7 h8
  rw [map_smul, h8, Pi.smul_apply]
  by_cases hx : x ∈ proj '' W
  · rw [h6 hx]
    obtain ⟨u, hu, -⟩ := hx
    obtain ⟨m, hm, -⟩ := hW.surjOn hu ⟨hu, rfl⟩
    exact inv_smul_smul₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hm)) _
  · rw [h7 hx, image_eq_zero_of_notMem_tsupport fun hx' => hx (hs hx'), zero_smul, smul_zero]

/-- **Descent**: a section whose products with cut-offs are of class `L²_1` on the manifold has
products with cut-offs of class `L²_1` on the orbifold. -/
theorem exists_jet_smul_of_cover {f : X → V} (hf : AEStronglyMeasurable f T.volume)
    (h : ∀ χ : Cover I X → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ → HasCompactSupport χ →
      ∃ J : F.cover.jets, F.cover.jetValue J =ᵐ[T.cover.volume] fun y => χ y • f (proj y))
    {θ : X → ℝ} (hθ : IsSmoothFunction I θ) (hc : HasCompactSupport θ) :
    ∃ P : F.jets, F.jetValue P =ᵐ[T.volume] fun x => θ x • f x := by
  obtain ⟨t, W, a, ρ, hW, hρ, -, hρW, -, hρ1⟩ :=
    exists_partition_isUniformized (I := I) hc.isCompact
  choose P hP using fun i => exists_jet_of_isUniformized (hW i) hf h (θ := fun x => ρ i x * θ x)
    (ContMDiff.mul (hρ i) hθ) hc.mul_left (tsupport_mul_subset_left.trans (hρW i))
  refine ⟨∑ i ∈ t, P i, ?_⟩
  rw [map_sum]
  filter_upwards [Lp.coeFn_finsetSum t fun i => F.jetValue (P i),
    (Finset.eventually_all t).2 fun i _ => hP i] with x h1 h2
  rw [h1, Finset.sum_apply, Finset.sum_congr rfl h2, ← Finset.sum_smul, ← Finset.sum_mul]
  by_cases hx : x ∈ tsupport θ
  · rw [hρ1 x hx, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

end FurtherProofs.Orbifold.MetricBundle
