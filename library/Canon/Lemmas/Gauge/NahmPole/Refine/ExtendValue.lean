/-
Extension by zero of local values to the weighted space of values at a Nahm pole.
-/
import Canon.Lemmas.Gauge.NahmPole.Annihilator.Support
import Canon.Lemmas.Gauge.NahmPole.Operator
import Canon.Lemmas.Gauge.NahmPole.Refine.Extend

/-!
# Extension by zero of weighted values

Square integrable values of the equations on the region of one chart that vanish off a set of the
manifold inside the core of the chart are moved to the other charts by the rule of change and give
an element of `y^λ L²` there, with a bound.  The element depends linearly on the values.

## Main definitions

* `KapustinWitten.Atlas.transportValue`: a value moved to another chart.
* `KapustinWitten.Atlas.extendValue`: the extension in every chart.

## Main results

* `KapustinWitten.EdgeLebesgue.exists_extend`: the element, with its bound.
* `KapustinWitten.EdgeLebesgue.exists_extend_clm`: the extension through a field of frames, as a
  bounded operator.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}

namespace Atlas

variable (𝒰 : Atlas P o)

/-- A weighted value at the point with coordinates `change c d z` in the chart `d`, moved to the
chart `c`. -/
def transportValue (lam : ℝ) (c d : Fin 𝒰.size) (z : Coord) (v : Target 𝔸) : Target 𝔸 :=
  (𝒰.change c d z 3 / z 3) ^ lam •
    conjTarget (𝒰.conjMap c d z) (pullTarget (jacobianOf (𝒰.change c d) z) v)

/-- Values on one region moved to the other charts over the core and extended by zero. -/
def extendValue (lam : ℝ) (k : Fin 𝒰.size) (u : Coord → Target 𝔸) (d : Fin 𝒰.size) :
    Coord → Target 𝔸 :=
  (𝒰.overlap d k).indicator fun z => 𝒰.transportValue lam d k z (u (𝒰.change d k z))

theorem transportValue_zero (lam : ℝ) (c d : Fin 𝒰.size) (z : Coord) :
    𝒰.transportValue lam c d z 0 = 0 := by
  simp [transportValue, conjTarget, pullTarget, pullTwo, Prod.ext_iff, funext_iff]

/-- The moved value obeys the rule of change. -/
theorem transportValue_rule (lam : ℝ) (c d : Fin 𝒰.size) {z : Coord} (hz : 0 < z 3)
    (hz' : 0 < 𝒰.change c d z 3) (v : Target 𝔸) :
    (∀ μ ν, z 3 ^ lam • (𝒰.transportValue lam c d z v).1 μ ν = ∑ κ, ∑ l,
      (𝒰.jacobian c d z μ κ * 𝒰.jacobian c d z ν l) •
        𝒰.carry c d z (𝒰.change c d z 3 ^ lam • v.1 κ l)) ∧
    z 3 ^ lam • (𝒰.transportValue lam c d z v).2.1 =
      𝒰.carry c d z (𝒰.change c d z 3 ^ lam • v.2.1) ∧
    z 3 ^ lam • (𝒰.transportValue lam c d z v).2.2 =
      𝒰.carry c d z (𝒰.change c d z 3 ^ lam • v.2.2) := by
  have e : z 3 ^ lam * (𝒰.change c d z 3 / z 3) ^ lam = 𝒰.change c d z 3 ^ lam := by
    rw [← Real.mul_rpow hz.le (div_pos hz' hz).le, mul_div_cancel₀ _ hz.ne']
  refine ⟨fun μ ν => ?_, ?_, ?_⟩
  · show z 3 ^ lam • (𝒰.change c d z 3 / z 3) ^ lam •
      𝒰.conjMap c d z (pullTwo (jacobianOf (𝒰.change c d) z) v.1 μ ν) = _
    rw [smul_smul, e]
    simp only [pullTwo, map_sum, map_smul, conjMap_apply, jacobianOf_change, carry_smul,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ => smul_comm _ _ _
  · simp only [transportValue, conjTarget, pullTarget, Prod.smul_fst, Prod.smul_snd, smul_smul, e,
      conjMap_apply, carry_smul]
  · simp only [transportValue, conjTarget, pullTarget, Prod.smul_snd, smul_smul, e, conjMap_apply,
      carry_smul]

/-- Moving values keeps the values of the equations. -/
theorem transportValue_mem [CompleteSpace 𝔸] (lam : ℝ) {c d : Fin 𝒰.size} {z : Coord}
    (hz : z ∈ 𝒰.overlap c d) {v : Target 𝔸} (hv : v ∈ equationValues G) :
    𝒰.transportValue lam c d z v ∈ equationValues G := by
  obtain ⟨h1, h2, h3⟩ := hv
  have hs : ∀ μ ν, pullTwo (jacobianOf (𝒰.change c d) z) v.1 ν μ =
      -pullTwo (jacobianOf (𝒰.change c d) z) v.1 μ ν := fun μ ν => by
    simp only [pullTwo, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ => by
      rw [(h1 κ l).1, smul_neg, mul_comm]
  refine ⟨fun μ ν => ⟨?_, Submodule.smul_mem _ _ (𝒰.carry_mem hz ?_)⟩,
    Submodule.smul_mem _ _ (𝒰.carry_mem hz h2), Submodule.smul_mem _ _ (𝒰.carry_mem hz h3)⟩
  · simp only [transportValue, conjTarget, pullTarget, Prod.smul_fst, Pi.smul_apply, hs μ ν,
      map_neg, smul_neg]
  · show pullTwo (jacobianOf (𝒰.change c d) z) v.1 μ ν ∈ _
    exact Submodule.sum_mem _ fun κ _ => Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (h1 κ l).2

/-- Moving values is bounded on an overlap. -/
theorem exists_norm_transportValue_le (lam : ℝ) (c d : Fin 𝒰.size) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ 𝒰.overlap c d, ∀ v, ‖𝒰.transportValue lam c d z v‖ ≤ M * ‖v‖ := by
  obtain ⟨B, hB, hb⟩ := 𝒰.exists_bound_change c d
  obtain ⟨a, b, ε, ha, hab, -, hr⟩ := 𝒰.exists_bound_ratio c d
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun r : ℝ => r ^ lam)
    (s := Icc a b) (continuousOn_id.rpow_const fun r hr => Or.inl (lt_of_lt_of_le ha hr.1).ne')
  refine ⟨max R 0 * (B + 16 * B ^ 3), by positivity, fun z hz v => ?_⟩
  obtain ⟨hJ, -, hσ, -⟩ := hb z hz
  have hle : B ≤ B + 16 * B ^ 3 := le_add_of_nonneg_right (by positivity)
  have h1 : ∀ κ l, ‖v.1 κ l‖ ≤ ‖v‖ := fun κ l =>
    (norm_le_pi_norm (v.1 κ) l).trans ((norm_le_pi_norm v.1 κ).trans (norm_fst_le v))
  have hp : ∀ μ ν, ‖pullTwo (jacobianOf (𝒰.change c d) z) v.1 μ ν‖ ≤ 16 * B ^ 2 * ‖v‖ :=
    fun μ ν => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => 4 * (B ^ 2 * ‖v‖))
      fun κ _ => (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => B ^ 2 * ‖v‖)
        fun l _ => ?_).trans_eq (by simp))).trans_eq (by simp; ring))
    rw [norm_smul, Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (mul_le_mul (hJ μ κ) (hJ ν l) (abs_nonneg _) hB) (h1 κ l) (norm_nonneg _)
      (by positivity)
  have hs : ∀ X : 𝔸, ‖X‖ ≤ ‖v‖ → ‖𝒰.conjMap c d z X‖ ≤ (B + 16 * B ^ 3) * ‖v‖ := fun X hX =>
    (hσ X).trans ((mul_le_mul_of_nonneg_left hX hB).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _)))
  have hC : ‖conjTarget (𝒰.conjMap c d z) (pullTarget (jacobianOf (𝒰.change c d) z) v)‖ ≤
      (B + 16 * B ^ 3) * ‖v‖ := by
    have h0 : 0 ≤ (B + 16 * B ^ 3) * ‖v‖ := by positivity
    refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg h0).2 fun μ =>
      (pi_norm_le_iff_of_nonneg h0).2 fun ν => ?_, norm_prod_le_iff.2
        ⟨hs _ ((norm_fst_le v.2).trans (norm_snd_le v)),
          hs _ ((norm_snd_le v.2).trans (norm_snd_le v))⟩⟩
    refine (hσ _).trans ((mul_le_mul_of_nonneg_left (hp μ ν) hB).trans ?_)
    nlinarith [mul_nonneg hB (norm_nonneg v)]
  rw [transportValue, norm_smul, mul_assoc]
  exact mul_le_mul ((hR _ (hr z hz).1).trans (le_max_left _ _)) hC (norm_nonneg _)
    (le_max_right _ _)

variable {𝒰} {lam : ℝ} {k : Fin 𝒰.size} {u : Coord → Target 𝔸}

/-- The extension vanishes off the set where the values live. -/
theorem extendValue_eq_zero {S : Set W} (hsupp : ∀ᵐ w ∂volume.restrict (𝒰.region k),
      param (𝒰.chart k) w ∉ S → u w = 0) (d : Fin 𝒰.size) :
    ∀ᵐ z ∂volume.restrict (𝒰.region d),
      param (𝒰.chart d) z ∉ S → 𝒰.extendValue lam k u d z = 0 := by
  filter_upwards [𝒰.ae_comp_change d k hsupp] with z hz hS
  by_cases hzO : z ∈ 𝒰.overlap d k
  · rw [extendValue, indicator_of_mem hzO, hz hzO.2 (by rwa [𝒰.param_change hzO]),
      transportValue_zero]
  · exact indicator_of_notMem hzO _

variable [FiniteDimensional ℝ 𝔸]

/-- The extended values are square integrable with a bound. -/
theorem exists_memLp_extendValue (lam : ℝ) (k d : Fin 𝒰.size) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : Coord → Target 𝔸, MemLp u 2 (volume.restrict (𝒰.region k)) →
      MemLp (𝒰.extendValue lam k u d) 2 (volume.restrict (𝒰.region d)) ∧
      ∫ z in 𝒰.region d, ‖𝒰.extendValue lam k u d z‖ ^ 2 ≤
        M * ∫ w in 𝒰.region k, ‖u w‖ ^ 2 := by
  obtain ⟨M, hM, hMb⟩ := 𝒰.exists_norm_transportValue_le lam d k
  obtain ⟨N, hN, hNb⟩ := 𝒰.exists_setIntegral_comp_change_le (V := Target 𝔸) d k
  refine ⟨M ^ 2 * N, by positivity, fun u hu => ?_⟩
  obtain ⟨huΦ, hle⟩ := hNb u hu
  set O := 𝒰.overlap d k
  have hO : IsOpen O := 𝒰.isOpen_overlap d k
  have hsub : O ⊆ 𝒰.region d := inter_subset_left
  set T : Coord → Target 𝔸 := fun z => 𝒰.transportValue lam d k z (u (𝒰.change d k z))
  have hJ : ∀ μ ν, AEStronglyMeasurable (fun z => jacobianOf (𝒰.change d k) z μ ν)
      (volume.restrict O) := fun μ ν =>
    ((continuous_apply ν).comp_continuousOn
      (((𝒰.isDiffeoOn_change d k).contDiffOn.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply
        continuousOn_const (g := fun _ => Pi.single μ 1))).aestronglyMeasurable hO.measurableSet
  have hr : AEStronglyMeasurable (fun z => (𝒰.change d k z 3 / z 3) ^ lam)
      (volume.restrict O) := by
    refine ContinuousOn.aestronglyMeasurable ?_ hO.measurableSet
    exact (((continuous_apply 3).comp_continuousOn (𝒰.contDiffOn_change d k).continuousOn).div
      (continuous_apply 3).continuousOn fun z hz => ne_of_gt (show (0 : ℝ) < z 3 from hz.1.2))
      |>.rpow_const fun z hz => Or.inl (ne_of_gt (div_pos
        (show (0 : ℝ) < 𝒰.change d k z 3 from (𝒰.change_mem_region hz).2)
        (show (0 : ℝ) < z 3 from hz.1.2)))
  have hσ : ∀ {f : Coord → 𝔸}, AEStronglyMeasurable f (volume.restrict O) →
      AEStronglyMeasurable (fun z => 𝒰.conjMap d k z (f z)) (volume.restrict O) := fun hf =>
    (((𝒰.contDiffOn_transition_overlap d k).1.continuousOn.aestronglyMeasurable
      hO.measurableSet).mul hf).mul
        ((𝒰.contDiffOn_transition_overlap d k).2.continuousOn.aestronglyMeasurable hO.measurableSet)
  have hω : ∀ κ l, AEStronglyMeasurable (fun z => (u (𝒰.change d k z)).1 κ l)
      (volume.restrict O) := fun κ l =>
    (show Continuous fun p : Target 𝔸 => p.1 κ l from (continuous_apply l).comp
      ((continuous_apply κ).comp continuous_fst)).comp_aestronglyMeasurable
      huΦ.aestronglyMeasurable
  have hTm : AEStronglyMeasurable T (volume.restrict O) := by
    have h2 : ∀ {f : Target 𝔸 → 𝔸}, Continuous f → AEStronglyMeasurable
        (fun z => 𝒰.conjMap d k z (f (u (𝒰.change d k z)))) (volume.restrict O) := fun hf =>
      hσ (hf.comp_aestronglyMeasurable huΦ.aestronglyMeasurable)
    refine hr.smul ((aestronglyMeasurable_of_eval fun μ => aestronglyMeasurable_of_eval fun ν =>
      hσ (f := fun z => pullTwo (jacobianOf (𝒰.change d k) z) (u (𝒰.change d k z)).1 μ ν) ?_).prodMk
      ((h2 (continuous_fst.comp continuous_snd)).prodMk (h2 (continuous_snd.comp continuous_snd))))
    simp only [pullTwo]
    exact Finset.aestronglyMeasurable_fun_sum _ fun κ _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun l _ => ((hJ μ κ).mul (hJ ν l)).smul (hω κ l)
  have hTb : ∀ᵐ z ∂volume.restrict O, ‖T z‖ ≤ M * ‖u (𝒰.change d k z)‖ :=
    (ae_restrict_iff' hO.measurableSet).2 (Eventually.of_forall fun z hz => hMb z hz _)
  have hT : MemLp T 2 (volume.restrict O) := huΦ.of_le_mul hTm hTb
  refine ⟨(memLp_indicator_iff_restrict hO.measurableSet).2
    (by rwa [Measure.restrict_restrict hO.measurableSet, inter_eq_left.2 hsub]), ?_⟩
  calc ∫ z in 𝒰.region d, ‖𝒰.extendValue lam k u d z‖ ^ 2
      = ∫ z in O, ‖T z‖ ^ 2 := by
        rw [← integral_indicator (𝒰.isOpen_region d).measurableSet,
          ← integral_indicator hO.measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ O
        · simp [extendValue, show z ∈ 𝒰.overlap d k from hz, hz, hsub hz, T]
        · by_cases hzd : z ∈ 𝒰.region d <;>
            simp [extendValue, show z ∉ 𝒰.overlap d k from hz, hz, hzd]
    _ ≤ ∫ z in O, M ^ 2 * ‖u (𝒰.change d k z)‖ ^ 2 :=
        integral_mono_ae hT.norm.integrable_sq (huΦ.norm.integrable_sq.const_mul _)
          (hTb.mono fun z hz => by
            show ‖T z‖ ^ 2 ≤ M ^ 2 * ‖u (𝒰.change d k z)‖ ^ 2
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) hz 2)
    _ ≤ M ^ 2 * N * ∫ w in 𝒰.region k, ‖u w‖ ^ 2 := by
        rw [integral_const_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left hle (sq_nonneg M)

/-- **The extension by zero is a weighted value.** -/
theorem isWeightedValue_extendValue
    (hV : ∀ᵐ w ∂volume.restrict (𝒰.region k), u w ∈ equationValues G) :
    𝒰.IsWeightedValue lam (𝒰.extendValue lam k u) := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  refine ⟨fun d => ?_, fun c d => ?_⟩
  · filter_upwards [𝒰.ae_comp_change d k hV] with z hz
    by_cases hzO : z ∈ 𝒰.overlap d k
    · rw [extendValue, indicator_of_mem hzO]
      exact 𝒰.transportValue_mem lam hzO (hz hzO.2)
    · rw [extendValue, indicator_of_notMem hzO]
      exact ⟨fun μ ν => ⟨by simp, zero_mem _⟩, zero_mem _, zero_mem _⟩
  · refine (ae_restrict_iff' (𝒰.isOpen_region c).measurableSet).2
      (Eventually.of_forall fun z hzc hzd => ?_)
    have hcd : z ∈ 𝒰.overlap c d := ⟨hzc, hzd⟩
    have hy : 0 < z 3 := hzc.2
    have hy' : 0 < 𝒰.change c d z 3 := (𝒰.change_mem_region hcd).2
    by_cases hk : param (𝒰.chart c) z ∈ 𝒰.core k
    · have hck : z ∈ 𝒰.overlap c k := ⟨hzc, hk⟩
      have hdk : 𝒰.change c d z ∈ 𝒰.overlap d k := by
        refine ⟨𝒰.change_mem_region hcd, ?_⟩
        rw [mem_preimage, 𝒰.param_change hcd]
        exact hk
      have hy'' : 0 < 𝒰.change d k (𝒰.change c d z) 3 := (𝒰.change_mem_region hdk).2
      obtain ⟨a, b, b'⟩ := 𝒰.transportValue_rule lam c k hy (𝒰.change_mem_region hck).2
        (u (𝒰.change c k z))
      obtain ⟨p, q, q'⟩ := 𝒰.transportValue_rule lam d k hy' hy''
        (u (𝒰.change d k (𝒰.change c d z)))
      simp only [extendValue, indicator_of_mem hck, indicator_of_mem hdk]
      simp only [𝒰.change_trans k hcd] at p q q' ⊢
      refine ⟨fun μ ν => ?_, ?_, ?_⟩
      · simp only [a, p, ← 𝒰.conjMap_apply c d, map_sum, map_smul, Finset.smul_sum, smul_smul]
        simp only [conjMap_apply, 𝒰.carry_trans hcd hck, 𝒰.jacobian_trans hcd hck μ,
          𝒰.jacobian_trans hcd hck ν, Finset.sum_mul, Finset.mul_sum, Finset.sum_smul]
        conv_rhs => enter [2, κ]; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        conv_rhs => enter [2, i, 2, κ]; rw [Finset.sum_comm]
        conv_rhs => enter [2, i]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ => ?_
        congr 1
        ring
      · rw [b, q, 𝒰.carry_trans hcd hck]
      · rw [b', q', 𝒰.carry_trans hcd hck]
    · have hdk : 𝒰.change c d z ∉ 𝒰.overlap d k := fun h => hk (by
        rw [← 𝒰.param_change hcd]; exact h.2)
      simp [extendValue, indicator_of_notMem (fun h : z ∈ 𝒰.overlap c k => hk h.2),
        indicator_of_notMem hdk, carry_zero]

end Atlas

namespace EdgeLebesgue

variable {𝒰 : Atlas P o} {lam : ℝ} [FiniteDimensional ℝ 𝔸]

/-- **Extension by zero.**  Square integrable values on one region that live over a set inside the
core are the reading of an element supported there, bounded by them. -/
theorem exists_extend (lam : ℝ) (k : Fin 𝒰.size) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ S ⊆ 𝒰.core k, ∀ u : Coord → Target 𝔸,
      MemLp u 2 (volume.restrict (𝒰.region k)) →
      (∀ᵐ w ∂volume.restrict (𝒰.region k), u w ∈ equationValues G) →
      (∀ᵐ w ∂volume.restrict (𝒰.region k), param (𝒰.chart k) w ∉ S → u w = 0) →
      ∃ f : EdgeLebesgue 𝒰 lam, f.rep k =ᵐ[volume.restrict (𝒰.region k)] u ∧ f.IsSupported S ∧
        ‖f‖ ≤ M * (eLpNorm u 2 (volume.restrict (𝒰.region k))).toReal := by
  choose M hM hMb using fun d => Atlas.exists_memLp_extendValue (𝒰 := 𝒰) lam k d
  refine ⟨Real.sqrt (∑ d, M d), Real.sqrt_nonneg _, fun S hS u hu hV hsupp => ?_⟩
  have hm := fun d => (hMb d u hu).1
  have hw : 𝒰.IsWeightedValue lam (𝒰.extendValue lam k u) := Atlas.isWeightedValue_extendValue hV
  let f : EdgeLebesgue 𝒰 lam := ⟨fun d => (hm d).toLp,
    𝒰.extendValue lam k u, fun d => (hm d).coeFn_toLp, hw⟩
  have hf : ∀ d, f.rep d =ᵐ[volume.restrict (𝒰.region d)] 𝒰.extendValue lam k u d := fun d =>
    (hm d).coeFn_toLp
  refine ⟨f, ?_, fun d => ?_, ?_⟩
  · filter_upwards [hf k, ae_restrict_mem (𝒰.isOpen_region k).measurableSet] with w hw hwk
    have hO : w ∈ 𝒰.overlap k k := ⟨hwk, hwk.1.2⟩
    have hid : 𝒰.change k k w = w := coords_param hwk.1.1
    have he : 𝒰.change k k =ᶠ[𝓝 w] id :=
      eventually_of_mem ((𝒰.isOpen_region k).mem_nhds hwk) fun y hy => coords_param hy.1.1
    have hJ : ∀ μ l, jacobianOf (𝒰.change k k) w μ l = if μ = l then 1 else 0 := fun μ l => by
      rw [Atlas.jacobianOf_change, Atlas.jacobian, he.fderiv_eq]
      simp [Pi.single_apply, eq_comm]
    have hT : P.transition (𝒰.triv k) (𝒰.triv k) (param (𝒰.chart k) w) = 1 :=
      P.transition_self _ _ (𝒰.source_subset k (param_mem_source hwk.1.1))
    have hy : w 3 ≠ 0 := ne_of_gt (show (0 : ℝ) < w 3 from hwk.2)
    rw [hw, Atlas.extendValue, indicator_of_mem hO, Atlas.transportValue, hid, div_self hy,
      Real.one_rpow, one_smul]
    refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_) <;>
      simp [conjTarget, pullTarget, pullTwo, Atlas.conjMap_apply, Atlas.carry, hT, hJ]
  · filter_upwards [hf d, Atlas.extendValue_eq_zero (lam := lam) hsupp d] with z h h1 hS'
    rw [h]
    exact h1 hS'
  · set E := (eLpNorm u 2 (volume.restrict (𝒰.region k))).toReal
    have hE : ∫ w in 𝒰.region k, ‖u w‖ ^ 2 = E ^ 2 :=
      (norm_sq_Lp_eq (hu.toLp u) hu.coeFn_toLp).symm.trans (by rw [Lp.norm_toLp])
    have hM0 : 0 ≤ ∑ d, M d := Finset.sum_nonneg fun d _ => hM d
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun d =>
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    refine (norm_sq_Lp_eq (f.1 d) (hf d)).trans_le ((hMb d u hu).2.trans ?_)
    rw [mul_pow, Real.sq_sqrt hM0]
    rw [hE]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ => hM i) (Finset.mem_univ d)) (sq_nonneg E)

variable {U : Set Coord} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- **Extension through frames.**  A bounded field of maps into the values of the equations, on a
measurable part of a region that lies over a set inside the core, gives a bounded operator from
square integrable functions there to the elements supported in the set. -/
theorem exists_extend_clm (lam : ℝ) {k : Fin 𝒰.size} {S : Set W} (hS : S ⊆ 𝒰.core k)
    (hUm : MeasurableSet U) (hUR : U ⊆ 𝒰.region k) (hUS : MapsTo (param (𝒰.chart k)) U S)
    {N : Coord → B →L[ℝ] Target 𝔸} (hN : AEStronglyMeasurable N (volume.restrict U))
    {C : ℝ} (hC : ∀ᵐ z ∂volume.restrict U, ‖N z‖ ≤ C)
    (hV : ∀ᵐ z ∂volume.restrict U, ∀ b, N z b ∈ equationValues G) :
    ∃ E : Lp B 2 (volume.restrict U) →L[ℝ] EdgeLebesgue 𝒰 lam, (∀ v, (E v).IsSupported S) ∧
      ∀ v, (E v).rep k =ᵐ[volume.restrict (𝒰.region k)] U.indicator fun z => N z (v z) := by
  obtain ⟨M, hM, hMb⟩ := exists_extend (𝒰 := 𝒰) lam k
  obtain ⟨Λ, hΛ⟩ := exists_clm_Lp_of_bound hN hC
  have hres : (volume.restrict (𝒰.region k)).restrict U = volume.restrict U := by
    rw [Measure.restrict_restrict hUm, inter_eq_left.2 hUR]
  have hf : ∀ v : Lp B 2 (volume.restrict U), ∃ f : EdgeLebesgue 𝒰 lam,
      f.rep k =ᵐ[volume.restrict (𝒰.region k)] U.indicator (fun z => N z (v z)) ∧
        f.IsSupported S ∧ ‖f‖ ≤ M * ‖Λ v‖ := fun v => by
    have hmem : MemLp (fun z => N z (v z)) 2 (volume.restrict U) :=
      (Lp.memLp (Λ v)).ae_eq (hΛ v)
    obtain ⟨f, h1, h2, h3⟩ := hMb S hS (U.indicator fun z => N z (v z))
      ((memLp_indicator_iff_restrict hUm).2 (by rwa [hres]))
      (((ae_restrict_iff' hUm).1 hV).filter_mono (ae_mono Measure.restrict_le_self) |>.mono
        fun z hz => by
          by_cases h : z ∈ U
          · rw [indicator_of_mem h]; exact hz h _
          · rw [indicator_of_notMem h]
            exact ⟨fun μ ν => ⟨by simp, zero_mem _⟩, zero_mem _, zero_mem _⟩)
      (Eventually.of_forall fun z hz => indicator_of_notMem (fun h => hz (hUS h)) _)
    refine ⟨f, h1, h2, h3.trans_eq ?_⟩
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hUm, hres, ← eLpNorm_congr_ae (hΛ v), Lp.norm_def]
  choose E hEk hES hEb using hf
  have hU : ∀ {p : Coord → Prop}, (∀ᵐ z ∂volume.restrict U, p z) →
      ∀ᵐ z ∂volume.restrict (𝒰.region k), z ∈ U → p z := fun {p} hp =>
    ae_restrict_of_ae ((ae_restrict_iff' hUm).1 hp)
  have hadd : ∀ v v', E (v + v') = E v + E v' := fun v v' => by
    refine eq_of_isSupported hS (hES _) (fun d => ?_) ?_
    · filter_upwards [hES v d, hES v' d, Lp.coeFn_add ((E v).1 d) ((E v').1 d)] with z h1 h2 h hz
      show ((E v).1 d + (E v').1 d : Lp (Target 𝔸) 2 _) z = 0
      rw [h, Pi.add_apply, show (E v).1 d z = 0 from h1 hz, show (E v').1 d z = 0 from h2 hz,
        add_zero]
    · filter_upwards [hEk (v + v'), hEk v, hEk v', Lp.coeFn_add ((E v).1 k) ((E v').1 k),
        hU (Lp.coeFn_add v v')] with z h h1 h2 hs hvv
      show (E (v + v')).rep k z = ((E v).1 k + (E v').1 k : Lp (Target 𝔸) 2 _) z
      rw [h, hs, Pi.add_apply, show (E v).1 k z = _ from h1, show (E v').1 k z = _ from h2]
      by_cases hzU : z ∈ U
      · rw [indicator_of_mem hzU, indicator_of_mem hzU, indicator_of_mem hzU, hvv hzU, Pi.add_apply,
          map_add]
      · simp [hzU]
  have hsmul : ∀ (r : ℝ) v, E (r • v) = r • E v := fun r v => by
    refine eq_of_isSupported hS (hES _) (fun d => ?_) ?_
    · filter_upwards [hES v d, Lp.coeFn_smul r ((E v).1 d)] with z h1 h hz
      show (r • (E v).1 d : Lp (Target 𝔸) 2 _) z = 0
      rw [h, Pi.smul_apply, show (E v).1 d z = 0 from h1 hz, smul_zero]
    · filter_upwards [hEk (r • v), hEk v, Lp.coeFn_smul r ((E v).1 k),
        hU (Lp.coeFn_smul r v)] with z h h1 hs hrv
      show (E (r • v)).rep k z = (r • (E v).1 k : Lp (Target 𝔸) 2 _) z
      rw [h, hs, Pi.smul_apply, show (E v).1 k z = _ from h1]
      by_cases hzU : z ∈ U
      · rw [indicator_of_mem hzU, indicator_of_mem hzU, hrv hzU, Pi.smul_apply, map_smul]
      · simp [hzU]
  exact ⟨LinearMap.mkContinuous ⟨⟨E, hadd⟩, hsmul⟩ (M * ‖Λ‖) fun v => (hEb v).trans
    ((mul_le_mul_of_nonneg_left (Λ.le_opNorm v) hM).trans_eq (mul_assoc _ _ _).symm),
    hES, hEk⟩

end EdgeLebesgue

end KapustinWitten

end
