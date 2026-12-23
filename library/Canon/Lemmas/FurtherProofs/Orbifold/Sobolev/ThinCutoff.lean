/-
Cut-offs of thin subsets of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Descent

/-!
# Cut-offs of thin subsets of orbifolds

A subset of an orbifold is thin if the set over it is so in the manifold over the orbifold.  The
averages over the fibres of the cut-offs on the manifold are cut-offs on the orbifold.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.exists_cutoff_of_isThin`.
-/

open scoped Manifold ContDiff ENNReal Topology NNReal
open Set MeasureTheory Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (IsThin)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [T2Space X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {n : ℕ} {T : MetricFrame I X n} {W : Set (Cover I X)} {a : Finset (Move I X)}

/-- **The average of a function over the fibres**, times a function with small support. -/
private theorem exists_average (T : MetricFrame I X n) (hW : IsUniformized W a) {ρ : X → ℝ}
    (hρ : IsSmoothFunction I ρ) (hc : HasCompactSupport ρ) (hs : tsupport ρ ⊆ proj '' W)
    (hρ1 : ∀ x, ρ x ∈ Icc 0 1) : ∃ B : ℝ≥0, ∀ g : Cover I X → ℝ, ContMDiff I 𝓘(ℝ) ∞ g →
      (∀ u, g u ∈ Icc 0 1) → ∃ f : X → ℝ, IsSmoothFunction I f ∧
        T.volume (tsupport f) ≤ T.cover.volume (tsupport g) ∧ (∀ x, f x ∈ Icc 0 (ρ x)) ∧
        (∀ x, (∀ u, proj u = x → ∀ᶠ v in 𝓝 u, g v = 1) → ∀ᶠ y in 𝓝 x, f y = ρ y) ∧
        ∀ i, eLpNorm (T.frameDeriv i f) 2 T.volume ≤
          B + eLpNorm (Manifold.frameDeriv T.cover.frame i g) 2 T.cover.volume := by
  set χ : Cover I X → ℝ := W.indicator (ρ ∘ proj) with hχ
  have h1 : ContMDiff I 𝓘(ℝ) ∞ χ := InstantonKnot.MetricBundle.isSmooth_trivial.1
    ((MetricBundle.isSmooth_trivial (T := T).2 hρ).indicator_comp_proj hc hW hs)
  have h2 : HasCompactSupport χ := hW.hasCompactSupport_indicator_comp_proj hc hs
  have h3 : tsupport χ ⊆ W :=
    (hW.tsupport_indicator_comp_proj_subset hc hs).trans inter_subset_left
  have hm {h : Cover I X → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) (i : Fin n) :
      StronglyMeasurable (Manifold.frameDeriv T.cover.frame i h) :=
    (funext (InstantonKnot.MetricBundle.deriv_trivial (T := T.cover) i h)) ▸
      (InstantonKnot.MetricBundle.isSmooth_trivial.2 hh).stronglyMeasurable_deriv i
  have hχm (i : Fin n) : MemLp (Manifold.frameDeriv T.cover.frame i χ) 2 T.cover.volume :=
    (funext (InstantonKnot.MetricBundle.deriv_trivial (T := T.cover) i χ)) ▸
      (InstantonKnot.MetricBundle.isSmooth_trivial.2 h1).memLp_deriv 2 h2 i
  set B : Fin n → ℝ≥0 := fun i =>
    (eLpNorm (Manifold.frameDeriv T.cover.frame i χ) 2 T.cover.volume).toNNReal
  refine ⟨∑ i, B i, fun g hg hg1 => ?_⟩
  set s : Cover I X → ℝ := fun u => χ u * g u with hs'
  obtain ⟨f, hf, hfs, h⟩ := (MetricBundle.trivial T ℝ).exists_push hW (s := s)
    (InstantonKnot.MetricBundle.isSmooth_trivial.2 (h1.mul hg)) h2.mul_right
    (tsupport_mul_subset_left.trans h3)
  have hF {u : Cover I X} (hu : u ∈ W) (hr : u ∈ regular) :
      (a.card : ℝ)⁻¹ * f (proj u) = ρ (proj u) * ((a.card : ℝ)⁻¹ * ∑ m ∈ a, g (move m u)) := by
    have h4 : ∑ m ∈ a, s (move m u) = ρ (proj u) * ∑ m ∈ a, g (move m u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [hs', hχ, indicator_of_mem (hW.mapsTo hm hu), Function.comp_apply,
        proj_move m (hW.subset_source hm hu)]
    rw [(h u hu hr).1, h4, mul_left_comm]
  have hfc : Continuous fun u : Cover I X => (a.card : ℝ)⁻¹ * f (proj u) :=
    continuous_const.mul ((MetricBundle.isSmooth_trivial.1 hf).continuous.comp continuous_proj)
  have hρc : Continuous fun u : Cover I X => ρ (proj u) := hρ.continuous.comp continuous_proj
  have hcs : IsCompact (proj '' tsupport s) :=
    (h2.mul_right (f' := g)).isCompact.image continuous_proj
  have hts : tsupport f ⊆ proj '' tsupport s :=
    closure_minimal (hfs.trans (image_mono (subset_tsupport _))) hcs.isClosed
  have h0 {x : X} (hx : x ∉ proj '' W) : x ∉ tsupport f := fun h4 =>
    hx (image_mono (tsupport_mul_subset_left.trans h3) (hts h4))
  have hle (x : X) : (a.card : ℝ)⁻¹ * f x ∈ Icc 0 (ρ x) := by
    have h4 : IsClosed {u : Cover I X | (a.card : ℝ)⁻¹ * f (proj u) ∈ Icc 0 (ρ (proj u))} :=
      (isClosed_le continuous_const hfc).inter (isClosed_le hfc hρc)
    have h5 := closure_minimal (s := (regular : Set (Cover I X))) (fun u hu => ?_) h4
      (dense_regular (lift x))
    · rwa [mem_ofPred_eq, proj_lift] at h5
    · rw [mem_ofPred_eq]
      by_cases hx : proj u ∈ proj '' W
      · obtain ⟨v, hv, hvu⟩ := hx
        have hr : v ∈ regular := by rwa [← lift_mem_regular_iff, hvu, lift_mem_regular_iff]
        rw [← hvu, hF hv hr]
        have h6 : ∑ m ∈ a, g (move m v) ≤ a.card := by
          simpa using Finset.sum_le_card_nsmul a _ 1 fun m _ => (hg1 (move m v)).2
        have h7 := Finset.sum_nonneg fun m (_ : m ∈ a) => (hg1 (move m v)).1
        have h8 : (a.card : ℝ)⁻¹ * ∑ m ∈ a, g (move m v) ≤ 1 :=
          (mul_le_mul_of_nonneg_left h6 (by positivity)).trans inv_mul_le_one
        exact ⟨mul_nonneg (hρ1 _).1 (by positivity), mul_le_of_le_one_right (hρ1 _).1 h8⟩
      · rw [image_eq_zero_of_notMem_tsupport (h0 hx), mul_zero]
        exact ⟨le_rfl, (hρ1 _).1⟩
  refine ⟨fun x => (a.card : ℝ)⁻¹ * f x, ?_, ?_, hle, ?_, ?_⟩
  · exact MetricBundle.isSmooth_trivial.1 (hf.const_smul (a.card : ℝ)⁻¹)
  · exact (measure_mono (tsupport_mul_subset_right.trans hts)).trans
      ((T.volume_image_le (isClosed_tsupport _).measurableSet hcs.measurableSet).trans
        (measure_mono tsupport_mul_subset_right))
  · intro x hx
    by_cases hxW : x ∈ proj '' W
    · obtain ⟨u, hu, rfl⟩ := hxW
      have h4 : ∀ᶠ v in 𝓝 u, v ∈ W ∧ ∀ m ∈ a, g (move m v) = 1 := by
        refine (hW.isOpen.eventually_mem hu).and ((Finset.eventually_all a).2 fun m hm => ?_)
        have h5 := hW.subset_source hm hu
        exact ((move m).continuousAt h5).eventually (hx _ (proj_move m h5))
      have h5 : ∀ᶠ v in 𝓝 u, (a.card : ℝ)⁻¹ * f (proj v) = ρ (proj v) := by
        filter_upwards [h4.eventually_nhds] with v hv
        refine eq_of_eventually_regular hfc.continuousAt hρc.continuousAt ?_
        filter_upwards [hv] with w hw hr
        rw [hF hw.1 hr, Finset.sum_congr rfl hw.2, Finset.sum_const, nsmul_one,
          inv_mul_cancel₀, mul_one]
        obtain ⟨m, hm, -⟩ := hW.surjOn hw.1 ⟨hw.1, rfl⟩
        exact Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hm)
      filter_upwards [isOpenMap_proj.image_mem_nhds h5] with y hy
      obtain ⟨v, hv, rfl⟩ := hy
      exact hv
    · have h4 := notMem_tsupport_iff_eventuallyEq.1 fun h4 => hxW (hs h4)
      filter_upwards [h4] with y hy
      have h5 := hle y
      rw [hy] at h5 ⊢
      exact le_antisymm h5.2 h5.1
  · intro i
    have h4 : T.frameDeriv i (fun x => (a.card : ℝ)⁻¹ * f x) =
        (a.card : ℝ)⁻¹ • T.frameDeriv i f := funext fun x =>
      T.frameDeriv_clm_apply i (.mul ℝ ℝ (a.card : ℝ)⁻¹) (hf.isDiffAt x)
    have h5 : eLpNorm (T.frameDeriv i f) 2 T.volume ≤
        a.card * eLpNorm (Manifold.frameDeriv T.cover.frame i s) 2 (T.cover.volume.restrict W) := by
      refine MetricFrame.eLpNorm_le_of_sum hW ?_ (hm (h1.mul hg) i).aestronglyMeasurable one_le_two
        ?_ fun x hx => ?_
      · exact (funext (MetricBundle.deriv_trivial (T := T) i f)) ▸
          (hf.stronglyMeasurable_deriv i).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hW.isOpen.measurableSet,
          ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular)]
          with u hu hu'
        have h6 := (h u hu (not_not.1 hu')).2 i
        rw [MetricBundle.deriv_trivial] at h6
        exact h6.trans (Finset.sum_congr rfl fun m _ =>
          InstantonKnot.MetricBundle.deriv_trivial _ _ _)
      · exact T.frameDeriv_eq_zero_of_notMem_tsupport i (h0 hx)
    have h6 : ‖(a.card : ℝ)⁻¹‖ₑ * (a.card : ℝ≥0∞) ≤ 1 := by
      have h7 : (a.card : ℝ≥0∞) = ‖(a.card : ℝ)‖ₑ := by simp
      rw [h7, ← enorm_mul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
      exact ENNReal.ofReal_le_one.2 inv_mul_le_one
    rw [h4, eLpNorm_const_smul]
    refine (mul_le_mul_right h5 _).trans ?_
    rw [← mul_assoc]
    refine (mul_le_of_le_one_left zero_le h6).trans
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_)
    have h7 : Manifold.frameDeriv T.cover.frame i s =
        χ * Manifold.frameDeriv T.cover.frame i g + Manifold.frameDeriv T.cover.frame i χ * g :=
      funext fun x => frameDeriv_mul_of_contMDiff h1 hg i x
    rw [h7, add_comm]
    refine (eLpNorm_add_le ?_ ?_ one_le_two).trans (add_le_add ?_ ?_)
    · exact ((hm h1 i).mul hg.continuous.stronglyMeasurable).aestronglyMeasurable
    · exact (h1.continuous.stronglyMeasurable.mul (hm hg i)).aestronglyMeasurable
    · refine (eLpNorm_mono (g := Manifold.frameDeriv T.cover.frame i χ) fun u => ?_).trans ?_
      · rw [Pi.mul_apply, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          ((Real.norm_of_nonneg (hg1 u).1).trans_le (hg1 u).2)
      · rw [← ENNReal.coe_toNNReal (hχm i).eLpNorm_ne_top]
        exact ENNReal.coe_le_coe.2
          (Finset.single_le_sum (f := B) (fun _ _ => zero_le) (Finset.mem_univ i))
    · refine eLpNorm_mono fun u => ?_
      rw [Pi.mul_apply, norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      by_cases hu : u ∈ W
      · rw [hχ, indicator_of_mem hu]
        exact (Real.norm_of_nonneg (hρ1 _).1).trans_le (hρ1 _).2
      · rw [hχ, indicator_of_notMem hu, norm_zero]
        exact zero_le_one

omit [I.Boundaryless] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- A set with a thin preimage is closed. -/
theorem isClosed_of_isThin {S : Set X} (hS : IsThin T.cover (proj ⁻¹' S)) : IsClosed S :=
  (isOpenQuotientMap_proj I X).isQuotientMap.isClosed_preimage.1 hS.isClosed

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] in
/-- A partition of unity on a compact set, with sums of at most one elsewhere. -/
private theorem exists_partition_le_one {K : Set X} (hK : IsCompact K) :
    ∃ (t : Finset X) (W : X → Set (Cover I X)) (s : X → Finset (Move I X)) (ρ : X → X → ℝ),
      (∀ i, IsUniformized (W i) (s i)) ∧ (∀ i, IsSmoothFunction I (ρ i)) ∧
        (∀ i, HasCompactSupport (ρ i)) ∧ (∀ i, tsupport (ρ i) ⊆ proj '' W i) ∧
          (∀ i x, 0 ≤ ρ i x) ∧ (∀ x ∈ K, ∑ i ∈ t, ρ i x = 1) ∧ ∀ x, ∑ i ∈ t, ρ i x ≤ 1 := by
  obtain ⟨t, W, s, ρ, h1, h2, h3, h4, h5, h6⟩ := exists_partition_isUniformized (I := I) hK
  have h7 (x : X) : 0 < 1 + (∑ i ∈ t, ρ i x) ^ 2 := by positivity
  have h8 : IsSmoothFunction I fun x => 2 / (1 + (∑ i ∈ t, ρ i x) ^ 2) :=
    contMDiff_const.div₀ (contMDiff_const.add ((contMDiff_finsetSum fun i _ => h2 i).pow 2))
      fun u => (h7 _).ne'
  have h9 (i) : IsSmoothFunction I fun x => ρ i x * (2 / (1 + (∑ i ∈ t, ρ i x) ^ 2)) :=
    ContMDiff.mul (h2 i) h8
  refine ⟨t, W, s, _, h1, h9, fun i => (h3 i).mul_right,
    fun i => tsupport_mul_subset_left.trans (h4 i),
    fun i x => mul_nonneg (h5 i x) (div_nonneg zero_le_two (h7 x).le), fun x hx => ?_, fun x => ?_⟩
  · rw [← Finset.sum_mul, h6 x hx]
    norm_num
  · rw [← Finset.sum_mul, mul_div_assoc', div_le_one (h7 x)]
    nlinarith [sq_nonneg (∑ i ∈ t, ρ i x - 1)]

/-- **Cut-offs of compact thin sets**, with small support and bounded energy. -/
theorem MetricFrame.exists_cutoff_of_isThin {S : Set X} (hS : IsThin T.cover (proj ⁻¹' S))
    (hc : IsCompact S) : ∃ C : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε → ∃ η : X → ℝ, IsSmoothFunction I η ∧
      (∀ x, η x ∈ Icc 0 1) ∧ (∀ᶠ x in 𝓝ˢ S, η x = 0) ∧
      T.volume (tsupport fun x => 1 - η x) ≤ ε ∧
      ∀ i, ∫⁻ x, ‖T.frameDeriv i η x‖ₑ ^ 2 ∂T.volume ≤ C := by
  obtain ⟨C, hC⟩ := hS.exists_bound
  have := locallyCompactSpace_quotient I X
  obtain ⟨K, hK, hSK⟩ := exists_compact_superset hc
  obtain ⟨t, W, a, ρ, hW, hρ, hρc, hρW, hρ0, hρ1, hρ2⟩ := exists_partition_le_one (I := I) hK
  have hle (i) (hi : i ∈ t) (x : X) : ρ i x ∈ Icc 0 1 :=
    ⟨hρ0 i x, (Finset.single_le_sum (fun i _ => hρ0 i x) hi).trans (hρ2 x)⟩
  choose! B hB using fun i (hi : i ∈ t) =>
    exists_average T (hW i) (hρ i) (hρc i) (hρW i) (hle i hi)
  set D : ℝ≥0 := ∑ i ∈ t, (B i + NNReal.sqrt C)
  refine ⟨D ^ 2, fun ε hε => ?_⟩
  obtain ⟨η, hη, hη1, hη0, hηε, hηC⟩ := hC (ε / t.card) (ENNReal.div_pos hε.ne' (by simp))
  set g : Cover I X → ℝ := fun u => 1 - η u
  have hg : ContMDiff I 𝓘(ℝ) ∞ g := contMDiff_const.sub hη
  choose! f hf hfε hf1 hf0 hfd using fun i (hi : i ∈ t) =>
    hB i hi g hg fun u => ⟨sub_nonneg.2 (hη1 u).2, sub_le_self 1 (hη1 u).1⟩
  have hs (x : X) : 1 - (1 - ∑ i ∈ t, f i x) = ∑ i ∈ t, f i x := sub_sub_cancel _ _
  have hfs : IsSmoothFunction I fun x => ∑ i ∈ t, f i x := contMDiff_finsetSum hf
  have hηs : IsSmoothFunction I fun x => 1 - ∑ i ∈ t, f i x :=
    contMDiff_const.sub (contMDiff_finsetSum hf)
  refine ⟨fun x => 1 - ∑ i ∈ t, f i x, hηs, fun x => ?_, ?_, ?_, fun j => ?_⟩
  · have h1 := (Finset.sum_le_sum fun i hi => (hf1 i hi x).2).trans (hρ2 x)
    exact ⟨sub_nonneg.2 h1, sub_le_self 1 (Finset.sum_nonneg fun i hi => (hf1 i hi x).1)⟩
  · refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    have h1 (i) (hi : i ∈ t) := hf0 i hi x fun u hu => by
      filter_upwards [eventually_nhdsSet_iff_forall.1 hη0 u (by rwa [mem_preimage, hu])] with v hv
      exact sub_eq_self.2 hv
    filter_upwards [(Finset.eventually_all t).2 h1, mem_interior_iff_mem_nhds.1 (hSK hx)]
      with y hy hyK
    rw [Finset.sum_congr rfl hy, hρ1 y hyK, sub_self]
  · simp only [hs]
    have h1 : tsupport (fun x => ∑ i ∈ t, f i x) ⊆ ⋃ i ∈ t, tsupport (f i) := by
      refine closure_minimal (fun x hx => ?_)
        (isClosed_biUnion_finset fun i _ => isClosed_tsupport _)
      obtain ⟨i, hi, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      exact mem_iUnion₂.2 ⟨i, hi, subset_tsupport _ hi'⟩
    refine (measure_mono h1).trans ((measure_biUnion_finset_le t _).trans
      ((Finset.sum_le_card_nsmul t _ _ fun i hi => (hfε i hi).trans hηε).trans ?_))
    rw [nsmul_eq_mul]
    exact ENNReal.mul_div_le
  · have h1 : eLpNorm (Manifold.frameDeriv T.cover.frame j g) 2 T.cover.volume ≤ NNReal.sqrt C := by
      have h2 : Manifold.frameDeriv T.cover.frame j g = -Manifold.frameDeriv T.cover.frame j η := by
        funext u
        refine eq_neg_of_add_eq_zero_left ((Manifold.frameDeriv_fun_add _ _
          (hg.mdifferentiableAt (by simp)) (hη.mdifferentiableAt (by simp))).symm.trans ?_)
        simp only [g, sub_add_cancel]
        exact Manifold.frameDeriv_fun_const _ _ 1 u
      rw [h2, eLpNorm_neg]
      refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
      rw [InstantonKnot.eLpNorm_two_sq, ← ENNReal.coe_pow, NNReal.sq_sqrt]
      exact hηC j
    have h2 : T.frameDeriv j (fun x => 1 - ∑ i ∈ t, f i x) = -∑ i ∈ t, T.frameDeriv j (f i) := by
      funext x
      rw [Pi.neg_apply, Finset.sum_apply,
        ← T.frameDeriv_finsetSum j t fun i hi => (hf i hi).isDiffFunctionAt x]
      refine eq_neg_of_add_eq_zero_left ((T.frameDeriv_fun_add j (hηs.isDiffFunctionAt x)
        (hfs.isDiffFunctionAt x)).symm.trans ?_)
      simp only [sub_add_cancel]
      exact T.frameDeriv_fun_const j 1 x
    rw [← InstantonKnot.eLpNorm_two_sq, h2, eLpNorm_neg, ENNReal.coe_pow]
    gcongr
    refine (eLpNorm_sum_le (fun i hi => ?_) one_le_two).trans ?_
    · have h3 := (MetricBundle.isSmooth_trivial (T := T).2 (hf i hi)).stronglyMeasurable_deriv j
      exact (funext (MetricBundle.deriv_trivial (T := T) j (f i))) ▸ h3.aestronglyMeasurable
    · rw [ENNReal.ofNNReal_finsetSum]
      exact Finset.sum_le_sum fun i hi => (hfd i hi j).trans (add_le_add le_rfl h1)

end FurtherProofs.Orbifold
