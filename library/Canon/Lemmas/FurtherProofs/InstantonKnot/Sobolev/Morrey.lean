/-
Functions on a framed manifold whose derivatives are bounded in a high Lebesgue space.
-/
import Canon.Lemmas.FloerAnalysis.LP.Morrey
import Canon.Lemmas.Manifold.SobolevEmbedding.ChartDeriv
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CovariantForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PieceTwist

/-!
# The inequality of Morrey for sections

Functions on a framed manifold whose derivatives are bounded in `Lᵖ`, where `p` is greater than the
dimension, are equicontinuous at each point.  The same holds for sections of a metric bundle in a
gauge, so along an ultrafilter such sections converge uniformly on compact sets.

## Main results

* `FurtherProofs.InstantonKnot.exists_nhds_enorm_sub_le`: functions.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_nhds_enorm_read_sub_le`: sections in a gauge.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_forall_enorm_sub_le`: convergence.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory Module Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **Morrey's inequality near a point.** -/
theorem exists_nhds_enorm_sub_le (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp : (finrank ℝ E : ℝ≥0∞) < p) (hp' : p ≠ ⊤) {U : Set M} (hU : U ∈ 𝓝 x₀)
    {K ε : ℝ≥0∞} (hK : K ≠ ⊤) (hε : 0 < ε) :
    ∃ N ∈ 𝓝 x₀, ∀ f : M → V, (∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, V) ∞ f x) →
      eLpNorm (fun x => WithLp.toLp 2 fun i => frameDeriv e i f x) p ((frameVolume e).restrict U) ≤
        K → ∀ x ∈ N, ‖f x - f x₀‖ₑ ≤ ε := by
  classical
  set μ := (finBasis ℝ E).addHaar
  set φ := extChartAt I x₀
  set T := φ.target
  have hT : IsOpen T := isOpen_extChartAt_target_of_boundaryless x₀
  have hW : T ∩ φ.symm ⁻¹' interior U ∈ 𝓝 (φ x₀) :=
    ((continuousOn_extChartAt_symm x₀).isOpen_inter_preimage hT isOpen_interior).mem_nhds
      ⟨mem_extChartAt_target x₀, by
        rw [mem_preimage, extChartAt_to_inv]
        exact mem_interior_iff_mem_nhds.2 hU⟩
  obtain ⟨r, hr, hrT⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hW
  set D := Metric.closedBall (φ x₀) r
  have hDc : IsCompact D := isCompact_closedBall _ _
  have hDm : MeasurableSet D := hDc.measurableSet
  have hD0 : μ D ≠ 0 := (Metric.measure_closedBall_pos μ _ hr).ne'
  have hDfin : μ D ≠ ⊤ := hDc.measure_lt_top.ne
  have hDT : D ⊆ T := hrT.trans inter_subset_left
  obtain ⟨m, hm, hmρ⟩ : ∃ m : ℝ, 0 < m ∧ ∀ y ∈ D, m ≤ (chartDensity e x₀ y).toReal :=
    hDc.exists_forall_le' ((contDiffOn_toReal_chartDensity he x₀).continuousOn.mono hDT)
      fun y hy => toReal_chartDensity_pos he x₀ (hDT hy)
  choose c hcs hcv using fun j => SobolevEmbedding.exists_coordinates he x₀ (finBasis ℝ E j)
  choose R hR using fun j i => hDc.exists_bound_of_continuousOn ((hcs j i).continuousOn.mono hDT)
  obtain ⟨Cb, hCb0, hCb⟩ := (finBasis ℝ E).exists_opNorm_le (F := V)
  set S : ℝ := Cb * ∑ j, ∑ i, |R j i| with hS
  have hS0 : 0 ≤ S := mul_nonneg hCb0.le (by positivity)
  set q := p.toReal with hq
  have hq1 : 1 < q := by
    rw [hq, ← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').2 hp1
  have hqn : (finrank ℝ E : ℝ) < q := by
    rw [hq, ← ENNReal.toReal_natCast]
    exact (ENNReal.toReal_lt_toReal (ENNReal.natCast_ne_top _) hp').2 hp
  have hq0 : 0 < q := one_pos.trans hq1
  set ν := (μ.restrict T).withDensity (chartDensity e x₀)
  have hμν : ENNReal.ofReal m • μ.restrict D ≤ ν := by
    refine le_trans ?_ (Measure.restrict_le_self (s := D))
    rw [restrict_withDensity hDm, Measure.restrict_restrict hDm, inter_eq_left.2 hDT,
      ← withDensity_const]
    exact withDensity_mono ((ae_restrict_iff' hDm).2 (ae_of_all _ fun z hz =>
      (ENNReal.ofReal_le_iff_le_toReal (chartDensity_ne_top he x₀ (hDT hz))).2 (hmρ z hz)))
  have hm0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.2 hm).ne'
  -- the bound
  set B : ℝ≥0∞ := μ D ^ (-(1 / q)) *
    (ENNReal.ofReal S ^ q * ((ENNReal.ofReal m)⁻¹ * K ^ q)) ^ (1 / q)
  have hB : B ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero hD0 hDfin)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top
          (ENNReal.inv_ne_top.2 hm0) (ENNReal.rpow_ne_top_of_nonneg hq0.le hK))))
  set a : ℝ := 4 * (q / (q - finrank ℝ E)) * (2 * r) ^ ((finrank ℝ E : ℝ) / q)
  set α : ℝ := 1 - (finrank ℝ E : ℝ) / q
  have hα : 0 < α := sub_pos.2 ((div_lt_one hq0).2 hqn)
  have hev : ∀ᶠ y in 𝓝 (φ x₀), y ∈ D ∧ ENNReal.ofReal (a * ‖y - φ x₀‖ ^ α) * B < ε := by
    refine (eventually_mem_set.2 (Metric.closedBall_mem_nhds _ hr)).and
      (Tendsto.eventually_lt_const (u := ε) (v := 0) hε ?_)
    have h1 : ContinuousAt (fun y => ENNReal.ofReal (a * ‖y - φ x₀‖ ^ α) * B) (φ x₀) :=
      (ENNReal.continuous_mul_const hB).continuousAt.comp
        (ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.mul
          ((continuousAt_id.sub continuousAt_const).norm.rpow_const (.inr hα.le))))
    have h2 : ENNReal.ofReal (a * ‖φ x₀ - φ x₀‖ ^ α) * B = 0 := by
      rw [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero, ENNReal.ofReal_zero, zero_mul]
    exact h2 ▸ h1.tendsto
  refine ⟨φ.source ∩ φ ⁻¹' {y | y ∈ D ∧ ENNReal.ofReal (a * ‖y - φ x₀‖ ^ α) * B < ε},
    inter_mem (extChartAt_source_mem_nhds x₀) ((continuousAt_extChartAt x₀).preimage_mem_nhds hev),
    fun f hf hfK x hx => ?_⟩
  set G : M → PiLp 2 fun _ : ι => V := fun x => WithLp.toLp 2 fun i => frameDeriv e i f x
  set u : E → V := f ∘ φ.symm
  have hfd (x : M) (hx : x ∈ interior U) := hf x (interior_subset hx)
  have hu (z : E) (hz : z ∈ D) : ContDiffAt ℝ ∞ u z := by
    refine contMDiffAt_iff_contDiffAt.1 ((hfd _ (hrT hz).2).comp z
      ((contMDiffOn_extChartAt_symm x₀).contMDiffAt (hT.mem_nhds (hDT hz))))
  have hbd (z : E) (hz : z ∈ D) : ‖fderiv ℝ u z‖ ≤ S * ‖G (φ.symm z)‖ := by
    have hd := (hfd _ (hrT hz).2).mdifferentiableAt (by simp)
    rw [hS, mul_assoc]
    refine hCb (by positivity) fun j => ?_
    rw [← hcv j z (hDT hz), map_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (le_trans ?_ (Finset.single_le_sum
      (f := fun j => (∑ i, |R j i|) * ‖G (φ.symm z)‖) (fun j _ => by positivity)
        (Finset.mem_univ j)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_smul, norm_smul, fderiv_comp_extChartAt_symm_chartVectorField (e i) x₀ (hDT hz) hd]
    exact mul_le_mul ((hR j i z hz).trans (le_abs_self _))
      (PiLp.norm_apply_le (G (φ.symm z)) i) (norm_nonneg _) (abs_nonneg _)
  have hGc : ContinuousOn G (interior U) := fun y hy => by
    refine ((PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i =>
      (contMDiffAt_frameDeriv ((he.contMDiffOn i).contMDiffAt univ_mem)
        (hfd y hy)).continuousAt)).continuousWithinAt
  set h : M → ℝ≥0∞ := (interior U).indicator fun x => ‖G x‖ₑ ^ q
  have hh : Measurable h := by
    rw [show h = (interior U).piecewise (fun x => ‖G x‖ₑ ^ q) 0 from piecewise_eq_indicator.symm]
    exact ((ENNReal.continuous_rpow_const (y := q)).comp_continuousOn
      hGc.enorm).measurable_piecewise continuousOn_const isOpen_interior.measurableSet
  have hhK : ∫⁻ y, h y ∂frameVolume e ≤ K ^ q := by
    rw [lintegral_indicator isOpen_interior.measurableSet]
    refine (lintegral_mono_set interior_subset).trans ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (one_pos.trans hp1).ne' hp', one_div,
      ENNReal.rpow_inv_le_iff hq0] at hfK
    exact hfK
  have hL : ∫⁻ z in D, ‖fderiv ℝ u z‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal S ^ q * ((ENNReal.ofReal m)⁻¹ * K ^ q) := by
    calc ∫⁻ z in D, ‖fderiv ℝ u z‖ₑ ^ q ∂μ
        ≤ ∫⁻ z in D, ENNReal.ofReal S ^ q * h (φ.symm z) ∂μ := by
          refine setLIntegral_mono' hDm fun z hz => ?_
          have h1 : h (φ.symm z) = ‖G (φ.symm z)‖ₑ ^ q :=
            indicator_of_mem (mem_preimage.1 (hrT hz).2) _
          rw [h1, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
          refine ENNReal.rpow_le_rpow ?_ hq0.le
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hS0]
          exact ENNReal.ofReal_le_ofReal (hbd z hz)
      _ = ENNReal.ofReal S ^ q * ∫⁻ z in D, h (φ.symm z) ∂μ :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)
      _ ≤ _ := by
          refine mul_le_mul' le_rfl ?_
          rw [← ENNReal.mul_le_mul_iff_right hm0 ENNReal.ofReal_ne_top, ← mul_assoc,
            ENNReal.mul_inv_cancel hm0 ENNReal.ofReal_ne_top, one_mul, ← smul_eq_mul,
            ← lintegral_smul_measure]
          refine (lintegral_mono' hμν le_rfl).trans ?_
          rw [← lintegral_map' hh.aemeasurable (aemeasurable_extChartAt_symm x₀ _ _)]
          exact (lintegral_mono' (le_iSup (chartVolume e) x₀) le_rfl).trans hhK
  have key := FloerAnalysis.enorm_sub_le_morrey_holder (μ := μ) (u := u) (u' := fderiv ℝ u)
    (p := q) (R := 2 * r) (convex_closedBall _ _) hDm (fun a ha b hb => by
      have h1 := dist_triangle_right b a (φ x₀)
      rw [dist_eq_norm] at h1
      linarith [Metric.mem_closedBall.1 ha, Metric.mem_closedBall.1 hb])
    hq1 hqn hD0 (fun z hz => ((hu z hz).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => ((hu z hz).continuousAt_fderiv (by simp)).continuousWithinAt)
    (Metric.mem_closedBall_self hr.le) hx.2.1
  simp only [u, Function.comp_apply, φ.left_inv hx.1, φ.left_inv (mem_extChartAt_source x₀)] at key
  refine key.trans (le_trans ?_ hx.2.2.le)
  rw [mul_assoc]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hL (by positivity)))

variable [SigmaCompactSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The norm of a section of a power on the domain of a gauge. -/
theorem eLpNorm_comp_val_piece (T : MetricFrame I M n) (k : T.Index) {W : Type*}
    [NormedAddCommGroup W] (h : M → W) (p : ℝ≥0∞) {U : Set M} (hU : MeasurableSet U) :
    eLpNorm (fun y : T.piece k => h y) p
        ((frameVolume (T.gaugeFrame k)).restrict (Subtype.val ⁻¹' U)) =
      eLpNorm h p (T.volume.restrict (U ∩ T.source k)) := by
  have hs : MeasurableSet (T.source k) := (T.isOpen_source k).measurableSet
  have hv : MeasurableEmbedding (Subtype.val : T.piece k → M) := MeasurableEmbedding.subtype_coe hs
  rw [← Measure.restrict_restrict hU, ← T.map_frameVolume_gaugeFrame k, hv.restrict_map,
    hv.eLpNorm_map_measure]
  rfl

namespace MetricBundle

/-- **Sections whose covariant derivatives are bounded in `Lᵖ`** are equicontinuous in a gauge. -/
theorem exists_nhds_enorm_read_sub_le (F : MetricBundle T V) (x₀ : M) {p : ℝ≥0∞} (hp1 : 1 < p)
    (hp : n < p) (hp' : p ≠ ⊤) {U : Set M} (hU : U ∈ 𝓝 x₀) {K ε : ℝ≥0∞} (hK : K ≠ ⊤)
    (hε : 0 < ε) : ∃ N ∈ 𝓝 x₀, ∀ g : M → V, (∀ x ∈ U, F.IsSmoothAt g x ∧ ‖g x‖ₑ ≤ K) →
      eLpNorm (F.gradient g) p (T.volume.restrict U) ≤ K →
        ∀ x ∈ N, ‖F.read (T.index x₀) g x - F.read (T.index x₀) g x₀‖ₑ ≤ ε := by
  set k := T.index x₀
  have hk : x₀ ∈ T.source k := T.mem_source_index x₀
  let b : Basis (Fin n) ℝ E := (T.isLocalFrameOn k).toBasisAt hk
  have hn : finrank ℝ E = n := by rw [finrank_eq_card_basis b, Fintype.card_fin]
  -- a neighbourhood where the potential is bounded
  set Φ : M → ℝ := fun y => ∑ i, ‖F.gaugeForm k i y‖
  have hΦ : ContinuousAt Φ x₀ := tendsto_finsetSum _ fun i _ =>
    (F.contMDiffAt_gaugeForm hk i).continuousAt.norm
  obtain ⟨W, hW, hWfin⟩ := T.volume.finiteAt_nhds x₀
  obtain ⟨U', hU's, hU'o, hxU'⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hU hW)
    (inter_mem (hΦ.eventually_lt_const (lt_add_one (Φ x₀))) ((T.isOpen_source k).mem_nhds hk)))
  have : IsFiniteMeasure (T.volume.restrict U') := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono fun y hy => (hU's hy).1.2).trans_lt hWfin⟩
  set C : ℝ := (Φ x₀ + 1) * K.toReal
  have hC : eLpNorm (fun _ : M => C) p (T.volume.restrict U') ≠ ⊤ := (memLp_const C).2.ne
  obtain ⟨N, hN, h⟩ := exists_nhds_enorm_sub_le (V := V) (T.isLocalFrameOn_gaugeFrame k)
    (⟨x₀, hk⟩ : T.piece k) hp1 (hn ▸ hp) hp'
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (hU'o.mem_nhds hxU'))
    (ENNReal.add_ne_top.2 ⟨hK, hC⟩) hε
  refine ⟨Subtype.val '' N, (T.isOpen_source k).isOpenEmbedding_subtypeVal.image_mem_nhds.2 hN,
    fun g hg hgK => ?_⟩
  have hgd (y : M) (hy : y ∈ U') : F.IsSmoothAt g y := (hg y (hU's hy).1.1).1
  have hrd (y : M) (hy : y ∈ U') : ContMDiffAt I 𝓘(ℝ, V) ∞ (F.read k g) y :=
    (isSmoothAt_iff (hU's hy).2.2).1 (hgd y hy)
  set D : M → PiLp 2 fun _ : Fin n => V := fun y =>
    WithLp.toLp 2 fun i => frameDeriv (T.gauge k) i (F.read k g) y
  have hD (y : M) (hy : y ∈ U') : ‖D y‖ ≤ ‖F.gradient g y‖ + C := by
    set P : PiLp 2 fun _ : Fin n => V := WithLp.toLp 2 fun i => F.gaugeForm k i y (F.read k g y)
    have h1 : D y = F.forms.read k (F.gradient g) y - P := by
      ext i : 1
      exact (eq_sub_of_add_eq (forms_read_gradient (hU's hy).2.2 (hgd y hy).isDiffAt i).symm)
    have h2 : ‖P‖ ≤ C := by
      have h3 : ‖P‖ ≤ ∑ i, ‖P i‖ := by
        refine abs_le_of_sq_le_sq' ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _) |>.2
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
      refine h3.trans ((Finset.sum_le_sum fun i _ => (F.gaugeForm k i y).le_opNorm _).trans ?_)
      rw [← Finset.sum_mul]
      refine mul_le_mul (hU's hy).2.1.le ?_ (norm_nonneg _) ?_
      · rw [read, LinearIsometryEquiv.norm_map, ← toReal_enorm]
        exact ENNReal.toReal_mono hK (hg y (hU's hy).1.1).2
      · exact add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one
    have h4 : ‖F.forms.read k (F.gradient g) y‖ = ‖F.gradient g y‖ :=
      LinearIsometryEquiv.norm_map _ _
    rw [h1, ← h4]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl h2)
  have h1 := h (fun y => F.read k g y) (fun y hy => contMDiffAt_subtype_iff.2 (hrd y hy)) ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact h1 y hy
  have h2 : eLpNorm (fun y : T.piece k => WithLp.toLp 2 fun i =>
      frameDeriv (T.gaugeFrame k) i (fun y => F.read k g y) y) p
        ((frameVolume (T.gaugeFrame k)).restrict (Subtype.val ⁻¹' U')) =
      eLpNorm D p (T.volume.restrict U') := by
    rw [← inter_eq_left.2 fun y (hy : y ∈ U') => (hU's hy).2.2,
      ← eLpNorm_comp_val_piece T k D p hU'o.measurableSet, inter_eq_left.2
        fun y (hy : y ∈ U') => (hU's hy).2.2]
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem (hU'o.measurableSet.preimage measurable_subtype_coe)] with y hy
    exact congrArg (WithLp.toLp 2) (funext fun i =>
      T.frameDeriv_gaugeFrame_eq ((hrd y hy).mdifferentiableAt (by simp)) i)
  refine h2.trans_le ?_
  have h3 : AEStronglyMeasurable (fun y => ‖F.gradient g y‖) (T.volume.restrict U') :=
    ContinuousOn.aestronglyMeasurable (fun y hy =>
      (hgd y hy).gradient.continuousAt_norm.continuousWithinAt) hU'o.measurableSet
  calc eLpNorm D p (T.volume.restrict U')
      ≤ eLpNorm (fun y => ‖F.gradient g y‖ + C) p (T.volume.restrict U') := by
        refine eLpNorm_mono_ae ?_
        filter_upwards [ae_restrict_mem hU'o.measurableSet] with y hy
        exact (hD y hy).trans (le_abs_self _)
    _ ≤ _ := by
        refine (eLpNorm_add_le h3 aestronglyMeasurable_const hp1.le).trans (add_le_add ?_ le_rfl)
        rw [eLpNorm_norm]
        exact (eLpNorm_mono_measure _ (Measure.restrict_mono (fun y hy => (hU's hy).1.1)
          le_rfl)).trans hgK

/-- **Sections whose covariant derivatives are bounded in `Lᵖ`** converge uniformly on compact sets
along ultrafilters. -/
theorem exists_forall_enorm_sub_le (F : MetricBundle T V) {p : ℝ≥0∞} (hp1 : 1 < p) (hp : n < p)
    (hp' : p ≠ ⊤) {κ : Type*} {l : Ultrafilter κ} {g : κ → M → V} {L : Set M} (hL : IsCompact L)
    (hg : ∀ x ∈ L, ∃ U ∈ 𝓝 x, ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ i in l,
      (∀ y ∈ U, F.IsSmoothAt (g i) y ∧ ‖g i y‖ₑ ≤ K) ∧
        eLpNorm (F.gradient (g i)) p (T.volume.restrict U) ≤ K) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ s ∈ l, ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ L, ‖g i x - g j x‖ₑ ≤ ε := by
  refine hL.induction_on (p := fun L => ∃ s ∈ l, ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ L, ‖g i x - g j x‖ₑ ≤ ε)
    ⟨univ, univ_mem, by simp⟩ (fun L L' hLL' ⟨s, hs, h⟩ => ⟨s, hs, fun i hi j hj x hx =>
      h i hi j hj x (hLL' hx)⟩) (fun L L' ⟨s, hs, h⟩ ⟨s', hs', h'⟩ => ⟨s ∩ s', inter_mem hs hs',
        fun i hi j hj x hx => hx.elim (h i hi.1 j hj.1 x) (h' i hi.2 j hj.2 x)⟩) fun x hx => ?_
  obtain ⟨U, hU, K, hK, hgK⟩ := hg x hx
  have hε4 : 0 < ε / 2 / 2 := ENNReal.half_pos (ENNReal.half_pos hε.ne').ne'
  obtain ⟨N, hN, h⟩ := F.exists_nhds_enorm_read_sub_le x hp1 hp hp' hU hK hε4
  set f : κ → V := fun i => F.read (T.index x) (g i) x
  have hf : ∀ᶠ i in l, f i ∈ Metric.closedBall 0 K.toReal := hgK.mono fun i hi => by
    rw [mem_closedBall_zero_iff, ← toReal_enorm]
    refine ENNReal.toReal_mono hK ((le_of_eq ?_).trans (hi.1 x (mem_of_mem_nhds hU)).2)
    exact (F.turn (T.index x) x).toLinearIsometry.enorm_map _
  obtain ⟨v, -, hv⟩ := (isCompact_closedBall (0 : V) K.toReal).ultrafilter_le_nhds (l.map f)
    (le_principal_iff.2 hf)
  have hv' : ∀ᶠ i in l, ‖f i - v‖ₑ ≤ ε / 2 / 2 := by
    have h1 : {w : V | ‖w - v‖ₑ ≤ ε / 2 / 2} ∈ 𝓝 v := by
      have h2 : ContinuousAt (fun w : V => ‖w - v‖ₑ) v :=
        (continuousAt_id.sub continuousAt_const).enorm
      refine (h2.eventually_lt_const (u := ε / 2 / 2) (by simpa using hε4)).mono fun w hw => hw.le
    exact hv h1
  refine ⟨N, mem_nhdsWithin_of_mem_nhds hN, _, hgK.and hv', fun i hi j hj y hy => ?_⟩
  have h1 (i : κ) (hi : i ∈ {i | ((∀ y ∈ U, F.IsSmoothAt (g i) y ∧ ‖g i y‖ₑ ≤ K) ∧
      eLpNorm (F.gradient (g i)) p (T.volume.restrict U) ≤ K) ∧ ‖f i - v‖ₑ ≤ ε / 2 / 2}) :
      ‖F.read (T.index x) (g i) y - v‖ₑ ≤ ε / 2 / 2 + ε / 2 / 2 := by
    have h2 := (enorm_add_le (F.read (T.index x) (g i) y - f i) (f i - v)).trans
      (add_le_add (h (g i) hi.1.1 hi.1.2 y hy) hi.2)
    rwa [sub_add_sub_cancel] at h2
  have h2 : ‖g i y - g j y‖ₑ =
      ‖(F.read (T.index x) (g i) y - v) - (F.read (T.index x) (g j) y - v)‖ₑ := by
    rw [sub_sub_sub_cancel_right, read, read, ← map_sub]
    exact ((F.turn (T.index x) y).toLinearIsometry.enorm_map _).symm
  rw [h2]
  exact enorm_sub_le.trans ((add_le_add (h1 i hi) (h1 j hj)).trans_eq (by
    rw [ENNReal.add_halves, ENNReal.add_halves]))

end MetricBundle

end FurtherProofs.InstantonKnot
