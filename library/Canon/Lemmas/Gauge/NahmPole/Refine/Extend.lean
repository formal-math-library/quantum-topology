/-
Extension by zero of local data to the weighted space of the Nahm pole.
-/
import Canon.Lemmas.Gauge.NahmPole.Complete
import Canon.Lemmas.Gauge.NahmPole.Forward.WeakGradient
import Canon.Lemmas.Gauge.NahmPole.Refine.Values
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Extension by zero of weighted jets

Weighted jets on the region of one chart, with values in the Lie algebra and weak derivatives,
that vanish off a closed set of the manifold inside the core of the chart, are moved to the other
charts by the rule of change and give an element of `y^λ H¹₀` there, with a bound.

## Main definitions

* `KapustinWitten.Atlas.extendJet`: the extension in every chart.
* `KapustinWitten.EdgeSobolev.IsSupported`: the readings vanish off a set of the manifold.

## Main results

* `KapustinWitten.Atlas.isWeightedForm_extendJet`: the extension is a weighted form.
* `KapustinWitten.EdgeSobolev.exists_extend`: the element, with its bound.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

/-- The square of the norm of a square integrable class is the integral of the squared norms of
a representative. -/
theorem norm_sq_Lp_eq {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {ν : Measure α}
    (f : Lp F 2 ν) {g : α → F} (hg : f =ᵐ[ν] g) : ‖f‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 ∂ν := by
  have hm : MemLp g 2 ν := (Lp.memLp f).ae_eq hg
  rw [Lp.norm_def, eLpNorm_congr_ae hg,
    hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg
      (norm_nonneg _) _) _)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
  norm_num

/-- A function into a finite product is measurable when its components are. -/
theorem aestronglyMeasurable_of_eval {α ι F : Type*} [MeasurableSpace α] [Fintype ι]
    [NormedAddCommGroup F] {ν : Measure α} {f : α → ι → F}
    (h : ∀ i, AEStronglyMeasurable (fun z => f z i) ν) : AEStronglyMeasurable f ν := by
  classical
  have e : f = fun z => ∑ i, (Pi.single i (f z i) : ι → F) :=
    funext fun z => (Finset.univ_sum_single (f z)).symm
  rw [e]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (continuous_single i).comp_aestronglyMeasurable (h i)

/-- The squared norm of a pair is at most the sum of the squares, in the integral. -/
theorem integral_norm_prod_sq_le {α F F' : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [NormedAddCommGroup F'] {ν : Measure α} {f : α → F} {g : α → F'} (hf : MemLp f 2 ν)
    (hg : MemLp g 2 ν) :
    ∫ z, ‖(f z, g z)‖ ^ 2 ∂ν ≤ (∫ z, ‖f z‖ ^ 2 ∂ν) + ∫ z, ‖g z‖ ^ 2 ∂ν := by
  rw [← integral_add hf.norm.integrable_sq hg.norm.integrable_sq]
  refine integral_mono (memLp_prod_iff.2 ⟨hf, hg⟩).norm.integrable_sq
    (hf.norm.integrable_sq.add hg.norm.integrable_sq) fun z => ?_
  simp only [Prod.norm_def]
  rcases max_choice ‖f z‖ ‖g z‖ with h | h <;> rw [h] <;>
    nlinarith [sq_nonneg ‖f z‖, sq_nonneg ‖g z‖]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}

namespace Atlas

/-- Weighted jets in the chart `k`, moved to the chart `d` over the core of `k` and extended by
zero. -/
def extendJet (𝒰 : Atlas P o) (lam : ℝ) (k : Fin 𝒰.size) (u : Coord → OneJet 𝔸)
    (d : Fin 𝒰.size) : Coord → OneJet 𝔸 :=
  (𝒰.overlap d k).indicator fun z => 𝒰.transportJet lam d k z (u (𝒰.change d k z))

variable {𝒰 : Atlas P o} {lam : ℝ} {k : Fin 𝒰.size} {u : Coord → OneJet 𝔸}

/-- The values of a moved jet. -/
theorem changeJet_fst (c d : Fin 𝒰.size) (z : Coord) (j : OneJet 𝔸) (μ : Fin 4) :
    (𝒰.changeJet c d z j).1 μ = ∑ ν, 𝒰.jacobian c d z μ ν • 𝒰.carry c d z (j.1 ν) := by
  simp [changeJet, conjJet, pullJet, pullOne, map_sum, jacobianOf_change, conjMap_apply]

/-- The weighted values of a moved jet. -/
theorem transportJet_fst (c d : Fin 𝒰.size) {z : Coord} (hz : 0 < z 3) (j : OneJet 𝔸) (μ : Fin 4) :
    z 3 ^ lam • (𝒰.transportJet lam c d z j).1 μ = ∑ ν, 𝒰.jacobian c d z μ ν •
      𝒰.carry c d z (𝒰.change c d z 3 ^ lam • j.1 ν) := by
  have h := congrArg (fun i : OneJet 𝔸 => i.1 μ)
    (unweight_weightJet lam hz (𝒰.changeJet c d z (unweight lam (𝒰.change c d z 3) j)))
  simp only [changeJet_fst] at h
  exact h

theorem transportJet_zero (c d : Fin 𝒰.size) (z : Coord) :
    𝒰.transportJet lam c d z 0 = 0 := by
  have h1 : unweight lam (𝒰.change c d z 3) (0 : OneJet 𝔸) = 0 :=
    Prod.ext (by simp [unweight]) (funext₂ fun μ ν => by simp [unweight])
  have h2 : 𝒰.changeJet c d z 0 = 0 := by simpa using 𝒰.changeJet_smul c d z 0 0
  rw [transportJet, h1, h2]
  exact Prod.ext (by simp [weightJet]) (funext₂ fun μ ν => by simp [weightJet])

/-- The extension vanishes off the set where the data live. -/
theorem extendJet_eq_zero {S : Set W} (hsupp : ∀ᵐ w ∂volume.restrict (𝒰.region k),
      param (𝒰.chart k) w ∉ S → u w = 0) (d : Fin 𝒰.size) :
    ∀ᵐ z ∂volume.restrict (𝒰.region d),
      param (𝒰.chart d) z ∉ S → 𝒰.extendJet lam k u d z = 0 := by
  filter_upwards [𝒰.ae_comp_change d k hsupp, ae_restrict_mem (𝒰.isOpen_region d).measurableSet]
    with z hz hzd hS
  by_cases hzO : z ∈ 𝒰.overlap d k
  · have h0 : u (𝒰.change d k z) = 0 := hz hzO.2 (by rwa [𝒰.param_change hzO])
    rw [extendJet, indicator_of_mem hzO, h0, transportJet_zero]
  · exact indicator_of_notMem hzO _

variable [FiniteDimensional ℝ 𝔸]

/-- The extended jets are square integrable with a bound. -/
theorem exists_memLp_extendJet (lam : ℝ) (k d : Fin 𝒰.size) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : Coord → OneJet 𝔸, MemLp u 2 (volume.restrict (𝒰.region k)) →
      IsWeakGradientOn (𝒰.region k) (fun w => (unweight lam (w 3) (u w)).1)
        (fun μ w => (unweight lam (w 3) (u w)).2 μ) →
      MemLp (𝒰.extendJet lam k u d) 2 (volume.restrict (𝒰.region d)) ∧
      ∫ z in 𝒰.region d, ‖𝒰.extendJet lam k u d z‖ ^ 2 ≤
        M * ∫ w in 𝒰.region k, ‖u w‖ ^ 2 := by
  obtain ⟨M, hM, hMb⟩ := 𝒰.exists_norm_transportJet_le lam d k
  obtain ⟨N, hN, hNb⟩ := 𝒰.exists_setIntegral_comp_change_le (V := OneJet 𝔸) d k
  refine ⟨M ^ 2 * N, by positivity, fun u hu hg => ?_⟩
  obtain ⟨huΦ, hle⟩ := hNb u hu
  have hO : IsOpen (𝒰.overlap d k) := 𝒰.isOpen_overlap d k
  have hsub : 𝒰.overlap d k ⊆ 𝒰.region d := inter_subset_left
  obtain ⟨hi, hi'⟩ := locallyIntegrableOn_unweight (lam := lam) hu
  obtain ⟨-, h1, h2⟩ := isWeakGradientOn_changeJet (c := d) (d := k)
    (u := fun w => unweight lam (w 3) (u w)) (hg.mono inter_subset_left)
    (hi.mono_set inter_subset_left) fun μ => (hi' μ).mono_set inter_subset_left
  set T : Coord → OneJet 𝔸 := fun z => 𝒰.transportJet lam d k z (u (𝒰.change d k z))
  set v : Coord → OneJet 𝔸 := fun z =>
    𝒰.changeJet d k z (unweight lam (𝒰.change d k z 3) (u (𝒰.change d k z)))
  have hv : AEStronglyMeasurable v (volume.restrict (𝒰.overlap d k)) := by
    have hA : ∀ μ, AEStronglyMeasurable (fun z => (v z).2 μ)
        (volume.restrict (𝒰.overlap d k)) := fun μ => (h2 μ).aestronglyMeasurable
    refine (h1.aestronglyMeasurable.prodMk (aestronglyMeasurable_of_eval hA)).congr ?_
    exact Eventually.of_forall fun z => rfl
  have hpow : ∀ p : ℝ, AEStronglyMeasurable (fun z : Coord => z 3 ^ p)
      (volume.restrict (𝒰.overlap d k)) := fun p =>
    ((continuous_apply 3).continuousOn.rpow_const fun z hz => Or.inl
      (ne_of_gt (show (0 : ℝ) < z 3 from (hsub hz).2))).aestronglyMeasurable hO.measurableSet
  have hTm : AEStronglyMeasurable T (volume.restrict (𝒰.overlap d k)) := by
    refine ((hpow (-lam)).smul (continuous_fst.comp_aestronglyMeasurable hv)).prodMk
      (aestronglyMeasurable_of_eval fun μ => aestronglyMeasurable_of_eval fun ν => ?_)
    have hp : Continuous fun j : OneJet 𝔸 => j.2 μ ν :=
      (continuous_apply ν).comp ((continuous_apply μ).comp continuous_snd)
    have hq : Continuous fun j : OneJet 𝔸 => j.1 ν := (continuous_apply ν).comp continuous_fst
    exact ((hpow (1 - lam)).smul (hp.comp_aestronglyMeasurable hv)).sub
      (((hpow (-lam)).smul (hq.comp_aestronglyMeasurable hv)).const_smul
        (if μ = 3 then lam else (0 : ℝ)))
  have hTb : ∀ᵐ z ∂volume.restrict (𝒰.overlap d k), ‖T z‖ ≤ M * ‖u (𝒰.change d k z)‖ :=
    (ae_restrict_iff' hO.measurableSet).2 (Eventually.of_forall fun z hz => hMb z hz _)
  have hT : MemLp T 2 (volume.restrict (𝒰.overlap d k)) := huΦ.of_le_mul hTm hTb
  refine ⟨(memLp_indicator_iff_restrict hO.measurableSet).2
    (by rwa [Measure.restrict_restrict hO.measurableSet, inter_eq_left.2 hsub]), ?_⟩
  calc ∫ z in 𝒰.region d, ‖𝒰.extendJet lam k u d z‖ ^ 2
      = ∫ z in 𝒰.overlap d k, ‖T z‖ ^ 2 := by
        rw [← integral_indicator (𝒰.isOpen_region d).measurableSet,
          ← integral_indicator hO.measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ 𝒰.overlap d k
        · simp [extendJet, hz, hsub hz, T]
        · by_cases hzd : z ∈ 𝒰.region d <;> simp [extendJet, hz, hzd]
    _ ≤ ∫ z in 𝒰.overlap d k, M ^ 2 * ‖u (𝒰.change d k z)‖ ^ 2 :=
        integral_mono_ae hT.norm.integrable_sq (huΦ.norm.integrable_sq.const_mul _)
          (hTb.mono fun z hz => by
            show ‖T z‖ ^ 2 ≤ M ^ 2 * ‖u (𝒰.change d k z)‖ ^ 2
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) hz 2)
    _ ≤ M ^ 2 * N * ∫ w in 𝒰.region k, ‖u w‖ ^ 2 := by
        rw [integral_const_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left hle (sq_nonneg M)

/-- **The extension by zero is a weighted form.** -/
theorem isWeightedForm_extendJet {S : Set W} (hS : IsClosed S) (hSk : S ⊆ 𝒰.core k)
    (hu : MemLp u 2 (volume.restrict (𝒰.region k)))
    (hV : ∀ᵐ w ∂volume.restrict (𝒰.region k),
      ∀ ν, (u w).1 ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hg : IsWeakGradientOn (𝒰.region k) (fun w => (unweight lam (w 3) (u w)).1)
      fun μ w => (unweight lam (w 3) (u w)).2 μ)
    (hsupp : ∀ᵐ w ∂volume.restrict (𝒰.region k), param (𝒰.chart k) w ∉ S → u w = 0) :
    𝒰.IsWeightedForm lam (𝒰.extendJet lam k u) := by
  have hcs : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  have hmem : ∀ d, MemLp (𝒰.extendJet lam k u d) 2 (volume.restrict (𝒰.region d)) := fun d =>
    ((Atlas.exists_memLp_extendJet (𝒰 := 𝒰) lam k d).choose_spec.2 u hu hg).1
  refine isWeightedForm_of_isWeakGradientOn hmem (fun d => ?_) (fun d χ hχ hχs hχd μ => ?_)
    fun c d => ?_
  · filter_upwards [𝒰.ae_comp_change d k hV, ae_restrict_mem (𝒰.isOpen_region d).measurableSet]
      with z hz hzd ν
    by_cases hzO : z ∈ 𝒰.overlap d k
    · have hy : (0 : ℝ) < z 3 := hzd.2
      rw [extendJet, indicator_of_mem hzO]
      have hne : z 3 ^ lam ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
      rw [← Submodule.smul_mem_iff _ hne, transportJet_fst d k hy]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
        (𝒰.carry_mem hzO (Submodule.smul_mem _ _ (hz hzO.2 l)))
    · rw [extendJet, indicator_of_notMem hzO]
      exact zero_mem _
  · -- the weak gradient, extended by zero from the overlap
    have hO := 𝒰.isOpen_overlap d k
    have hsub : 𝒰.overlap d k ⊆ 𝒰.region d := inter_subset_left
    obtain ⟨hi, hi'⟩ := locallyIntegrableOn_unweight (lam := lam) hu
    obtain ⟨hgr, -, -⟩ := isWeakGradientOn_changeJet (c := d) (d := k)
      (u := fun w => unweight lam (w 3) (u w)) (hg.mono inter_subset_left)
      (hi.mono_set inter_subset_left) fun μ => (hi' μ).mono_set inter_subset_left
    set S' : Set Coord := closure (𝒰.region d ∩ param (𝒰.chart d) ⁻¹' S)
    have hS' : ∀ z ∈ 𝒰.region d, z ∈ S' → param (𝒰.chart d) z ∈ S := fun z hzd hz => by
      have hc : ContinuousWithinAt (param (𝒰.chart d))
          (𝒰.region d ∩ param (𝒰.chart d) ⁻¹' S) z :=
        ((contMDiffOn_param (𝒰.isOrientedChart d).1).continuousOn z hzd.1.1).mono
          fun w hw => hw.1.1.1
      exact closure_minimal (image_subset_iff.2 inter_subset_right) hS
        (hc.mem_closure_image hz)
    set j : Coord → OneJet 𝔸 := fun z => unweight lam (z 3) (𝒰.extendJet lam k u d z)
    have hzero : ∀ᵐ z, z ∈ 𝒰.region d → z ∉ S' → j z = 0 := by
      filter_upwards [(ae_restrict_iff' (𝒰.isOpen_region d).measurableSet).1
        (extendJet_eq_zero (lam := lam) hsupp d)] with z hz hzd hzS
      show unweight lam (z 3) (𝒰.extendJet lam k u d z) = 0
      rw [hz hzd fun h => hzS (subset_closure ⟨hzd, h⟩)]
      exact Prod.ext (by simp [unweight]) (funext₂ fun μ ν => by simp [unweight])
    have heq : ∀ᵐ z, z ∈ 𝒰.region d → S'.indicator j z = j z := hzero.mono fun z hz hzd => by
      by_cases h : z ∈ S'
      · exact indicator_of_mem h _
      · rw [indicator_of_notMem h, hz hzd h]
    have hj : ∀ z ∈ 𝒰.overlap d k, 𝒰.changeJet d k z
        (unweight lam (𝒰.change d k z 3) (u (𝒰.change d k z))) = j z := fun z hz => by
      show _ = unweight lam (z 3) (𝒰.extendJet lam k u d z)
      rw [extendJet, indicator_of_mem hz, transportJet, unweight_weightJet lam hz.1.2]
    have key := (hgr.congr_ae (f' := fun z => (S'.indicator j z).1)
        (g' := fun μ z => (S'.indicator j z).2 μ)
        (heq.mono fun z hz hzO => by rw [hz (hsub hzO), ← hj z hzO])
        fun μ => heq.mono fun z hz hzO => by rw [hz (hsub hzO), ← hj z hzO]).extend
      (U := 𝒰.region d) hO isClosed_closure (fun z hz => ⟨hz.2, hSk (hS' z hz.2 hz.1)⟩)
      (fun z hz => by rw [indicator_of_notMem hz]; rfl)
      fun μ z hz => by rw [indicator_of_notMem hz]; rfl
    exact (key.congr_ae (f' := fun z => (j z).1) (g' := fun μ z => (j z).2 μ)
      (heq.mono fun z hz hzd => by rw [hz hzd])
      fun μ => heq.mono fun z hz hzd => by rw [hz hzd]) χ hχ hχs hχd μ
  · refine (ae_restrict_iff' (𝒰.isOpen_region c).measurableSet).2
      (Eventually.of_forall fun z hzc hzd μ => ?_)
    have hcd : z ∈ 𝒰.overlap c d := ⟨hzc, hzd⟩
    by_cases hk : param (𝒰.chart c) z ∈ 𝒰.core k
    · have hck : z ∈ 𝒰.overlap c k := ⟨hzc, hk⟩
      have hdk : 𝒰.change c d z ∈ 𝒰.overlap d k := by
        refine ⟨𝒰.change_mem_region hcd, ?_⟩
        rw [mem_preimage, 𝒰.param_change hcd]
        exact hk
      simp only [extendJet, indicator_of_mem hck, indicator_of_mem hdk]
      rw [transportJet_fst c k (show 0 < z 3 from hzc.2) _ μ]
      simp only [transportJet_fst d k (show 0 < 𝒰.change c d z 3 from (𝒰.change_mem_region hcd).2)]
      simp only [𝒰.change_trans k hcd, ← 𝒰.conjMap_apply c d, map_sum, map_smul, Finset.smul_sum,
        smul_smul, 𝒰.jacobian_trans hcd hck μ, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ => ?_
      rw [conjMap_apply, 𝒰.carry_trans hcd hck]
    · have hdk : 𝒰.change c d z ∉ 𝒰.overlap d k := fun h => hk (by
        rw [← 𝒰.param_change hcd]; exact h.2)
      simp [extendJet, indicator_of_notMem (fun h : z ∈ 𝒰.overlap c k => hk h.2),
        indicator_of_notMem hdk, carry_zero]

/-- In its own chart the extension is the data. -/
theorem extendJet_self_ae_eq {S : Set W} (hS : IsClosed S) (hSk : S ⊆ 𝒰.core k)
    (hu : MemLp u 2 (volume.restrict (𝒰.region k)))
    (hV : ∀ᵐ w ∂volume.restrict (𝒰.region k),
      ∀ ν, (u w).1 ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hg : IsWeakGradientOn (𝒰.region k) (fun w => (unweight lam (w 3) (u w)).1)
      fun μ w => (unweight lam (w 3) (u w)).2 μ)
    (hsupp : ∀ᵐ w ∂volume.restrict (𝒰.region k), param (𝒰.chart k) w ∉ S → u w = 0) :
    𝒰.extendJet lam k u k =ᵐ[volume.restrict (𝒰.region k)] u := by
  have hm := (𝒰.isOpen_region k).measurableSet
  have hex := ((Atlas.exists_memLp_extendJet (𝒰 := 𝒰) lam k k).choose_spec.2 u hu hg).1
  have hW := isWeightedForm_extendJet hS hSk hu hV hg hsupp
  have hid : ∀ w ∈ 𝒰.region k, 𝒰.change k k w = w := fun w hw => coords_param hw.1.1
  have hval : ∀ w ∈ 𝒰.region k, (unweight lam (w 3) (𝒰.extendJet lam k u k w)).1 =
      (unweight lam (w 3) (u w)).1 := fun w hw => by
    funext ν
    have hO : w ∈ 𝒰.overlap k k := ⟨hw, hw.1.2⟩
    show w 3 ^ lam • (𝒰.extendJet lam k u k w).1 ν = w 3 ^ lam • (u w).1 ν
    rw [extendJet, indicator_of_mem hO, transportJet_fst k k hw.2, hid w hw]
    have hJ : ∀ μ l, 𝒰.jacobian k k w μ l = if μ = l then 1 else 0 := fun μ l => by
      have he : 𝒰.change k k =ᶠ[𝓝 w] id :=
        eventually_of_mem ((𝒰.isOpen_region k).mem_nhds hw) hid
      simp [Atlas.jacobian, he.fderiv_eq, Pi.single_apply, eq_comm]
    have hT : P.transition (𝒰.triv k) (𝒰.triv k) (param (𝒰.chart k) w) = 1 :=
      P.transition_self _ _ (𝒰.source_subset k (param_mem_source hw.1.1))
    simp [hJ, Atlas.carry, hT]
  obtain ⟨-, hi⟩ := locallyIntegrableOn_unweight (lam := lam) hex
  obtain ⟨-, hi'⟩ := locallyIntegrableOn_unweight (lam := lam) hu
  have hd := fun μ => ((hW.isWeakGradientOn hex).congr_ae
    (f' := fun w => (unweight lam (w 3) (u w)).1) (Eventually.of_forall hval)
    fun _ => Eventually.of_forall fun _ _ => rfl).ae_eq (𝒰.isOpen_region k) hg hi hi' μ
  rw [Filter.EventuallyEq, ae_restrict_iff' hm]
  filter_upwards [eventually_all.2 hd] with w hw hwk
  rw [← weightJet_unweight lam hwk.2 (𝒰.extendJet lam k u k w),
    ← weightJet_unweight lam hwk.2 (u w)]
  exact congrArg _ (Prod.ext (hval w hwk) (funext fun μ => hw μ hwk))

end Atlas

namespace EdgeSobolev

variable [CompleteSpace 𝔸] {𝒰 : Atlas P o} {lam : ℝ}

/-- The readings of the element vanish almost everywhere off the set `S` of the manifold. -/
def IsSupported (f : EdgeSobolev 𝒰 lam) (S : Set W) : Prop :=
  ∀ d, ∀ᵐ z ∂volume.restrict (𝒰.region d), param (𝒰.chart d) z ∉ S → f.rep d z = 0

/-- An element is given by two square integrable weighted forms. -/
theorem exists_eq_ae {j₁ j₂ : Fin 𝒰.size → Coord → OneJet 𝔸}
    (hm₁ : ∀ c, MemLp (j₁ c) 2 (volume.restrict (𝒰.region c)))
    (hm₂ : ∀ c, MemLp (j₂ c) 2 (volume.restrict (𝒰.region c)))
    (h₁ : 𝒰.IsWeightedForm lam j₁) (h₂ : 𝒰.IsWeightedForm lam j₂) :
    ∃ f : EdgeSobolev 𝒰 lam,
      ∀ c, f.rep c =ᵐ[volume.restrict (𝒰.region c)] fun z => (j₁ c z, j₂ c z) := by
  have hm : ∀ c, MemLp (fun z => (j₁ c z, j₂ c z)) 2 (volume.restrict (𝒰.region c)) :=
    fun c => memLp_prod_iff.2 ⟨hm₁ c, hm₂ c⟩
  exact ⟨⟨fun c => (hm c).toLp, fun c z => (j₁ c z, j₂ c z), fun c => (hm c).coeFn_toLp, h₁, h₂⟩,
    fun c => (hm c).coeFn_toLp⟩

/-- The norm is bounded by bounds on the readings in every chart. -/
theorem norm_le_of_setIntegral_le (f : EdgeSobolev 𝒰 lam)
    {e : Fin 𝒰.size → Coord → OneJet 𝔸 × OneJet 𝔸}
    (hf : ∀ d, f.rep d =ᵐ[volume.restrict (𝒰.region d)] e d) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ d, ∫ z in 𝒰.region d, ‖e d z‖ ^ 2 ≤ C ^ 2) : ‖f‖ ≤ C :=
  (pi_norm_le_iff_of_nonneg hC).2 fun d =>
    le_of_pow_le_pow_left₀ two_ne_zero hC ((norm_sq_Lp_eq (f.1 d) (hf d)).trans_le (h d))

/-- **Extension by zero.**  A pair of local weighted jets that lives over a closed set inside the
core of a chart is the reading of an element supported there, bounded by the data. -/
theorem exists_extend [FiniteDimensional ℝ 𝔸] (k : Fin 𝒰.size) {S : Set W} (hS : IsClosed S)
    (hSk : S ⊆ 𝒰.core k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : Coord → OneJet 𝔸 × OneJet 𝔸,
      MemLp u 2 (volume.restrict (𝒰.region k)) →
      (∀ᵐ w ∂volume.restrict (𝒰.region k), ∀ ν,
        (u w).1.1 ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
          (u w).2.1 ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) →
      IsWeakGradientOn (𝒰.region k) (fun w => (unweight lam (w 3) (u w).1).1)
        (fun μ w => (unweight lam (w 3) (u w).1).2 μ) →
      IsWeakGradientOn (𝒰.region k) (fun w => (unweight lam (w 3) (u w).2).1)
        (fun μ w => (unweight lam (w 3) (u w).2).2 μ) →
      (∀ᵐ w ∂volume.restrict (𝒰.region k), param (𝒰.chart k) w ∉ S → u w = 0) →
      ∃ f : EdgeSobolev 𝒰 lam, f.rep k =ᵐ[volume.restrict (𝒰.region k)] u ∧ f.IsSupported S ∧
        ‖f‖ ≤ M * (eLpNorm u 2 (volume.restrict (𝒰.region k))).toReal := by
  choose M hM hMb using fun d => Atlas.exists_memLp_extendJet (𝒰 := 𝒰) lam k d
  refine ⟨Real.sqrt (2 * ∑ d, M d), Real.sqrt_nonneg _, fun u hu hV hg₁ hg₂ hsupp => ?_⟩
  obtain ⟨hu₁, hu₂⟩ : MemLp (fun w => (u w).1) 2 (volume.restrict (𝒰.region k)) ∧
      MemLp (fun w => (u w).2) 2 (volume.restrict (𝒰.region k)) := memLp_prod_iff.1 hu
  have hs₁ : ∀ᵐ w ∂volume.restrict (𝒰.region k), param (𝒰.chart k) w ∉ S → (u w).1 = 0 :=
    hsupp.mono fun w h hw => by rw [h hw]; rfl
  have hs₂ : ∀ᵐ w ∂volume.restrict (𝒰.region k), param (𝒰.chart k) w ∉ S → (u w).2 = 0 :=
    hsupp.mono fun w h hw => by rw [h hw]; rfl
  set e₁ := 𝒰.extendJet lam k fun w => (u w).1
  set e₂ := 𝒰.extendJet lam k fun w => (u w).2
  have hm₁ := fun d => hMb d _ hu₁ hg₁
  have hm₂ := fun d => hMb d _ hu₂ hg₂
  have hw₁ : 𝒰.IsWeightedForm lam e₁ :=
    Atlas.isWeightedForm_extendJet hS hSk hu₁ (hV.mono fun w h ν => (h ν).1) hg₁ hs₁
  have hw₂ : 𝒰.IsWeightedForm lam e₂ :=
    Atlas.isWeightedForm_extendJet hS hSk hu₂ (hV.mono fun w h ν => (h ν).2) hg₂ hs₂
  obtain ⟨f, hf⟩ := EdgeSobolev.exists_eq_ae (fun d => (hm₁ d).1) (fun d => (hm₂ d).1) hw₁ hw₂
  refine ⟨f, ?_, fun d => ?_, ?_⟩
  · filter_upwards [hf k,
      Atlas.extendJet_self_ae_eq hS hSk hu₁ (hV.mono fun w h ν => (h ν).1) hg₁ hs₁,
      Atlas.extendJet_self_ae_eq hS hSk hu₂ (hV.mono fun w h ν => (h ν).2) hg₂ hs₂] with w h h1 h2
    rw [h]
    exact Prod.ext h1 h2
  · filter_upwards [hf d, Atlas.extendJet_eq_zero (lam := lam) hs₁ d,
      Atlas.extendJet_eq_zero (lam := lam) hs₂ d] with z h h1 h2 hS
    rw [h]
    exact Prod.ext (h1 hS) (h2 hS)
  · set E := (eLpNorm u 2 (volume.restrict (𝒰.region k))).toReal
    have hE : ∫ w in 𝒰.region k, ‖u w‖ ^ 2 = E ^ 2 :=
      (norm_sq_Lp_eq (hu.toLp u) hu.coeFn_toLp).symm.trans (by rw [Lp.norm_toLp])
    have hbd : ∀ {p : Coord → OneJet 𝔸}, MemLp p 2 (volume.restrict (𝒰.region k)) →
        (∀ w, ‖p w‖ ≤ ‖u w‖) → ∫ w in 𝒰.region k, ‖p w‖ ^ 2 ≤ E ^ 2 := fun hp h => by
      rw [← hE]
      exact integral_mono hp.norm.integrable_sq hu.norm.integrable_sq
        fun w => pow_le_pow_left₀ (norm_nonneg _) (h w) 2
    have hM0 : 0 ≤ 2 * ∑ d, M d := by
      have := Finset.sum_nonneg fun d (_ : d ∈ Finset.univ) => hM d
      positivity
    refine f.norm_le_of_setIntegral_le hf (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
      fun d => ?_
    rw [mul_pow, Real.sq_sqrt hM0]
    calc _ ≤ _ := integral_norm_prod_sq_le (hm₁ d).1 (hm₂ d).1
      _ ≤ M d * E ^ 2 + M d * E ^ 2 := add_le_add
          ((hm₁ d).2.trans (mul_le_mul_of_nonneg_left (hbd hu₁ fun w => norm_fst_le _) (hM d)))
          ((hm₂ d).2.trans (mul_le_mul_of_nonneg_left (hbd hu₂ fun w => norm_snd_le _) (hM d)))
      _ ≤ 2 * (∑ d, M d) * E ^ 2 := by
          have := Finset.single_le_sum (fun i _ => hM i) (Finset.mem_univ d)
          nlinarith [sq_nonneg E]

end EdgeSobolev

end KapustinWitten

end
