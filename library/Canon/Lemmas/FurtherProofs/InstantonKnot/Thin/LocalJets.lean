/-
Sections with bounded derivatives off a thin set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrderSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.LocalJet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Union

/-!
# Bounded sections off a thin set

A section which is smooth off a thin set, bounded together with its derivatives on compact sets, is
of local class `L²_1`.

## Main results

* `FurtherProofs.InstantonKnot.IsThin.isLocalJet`: the local class.
-/

open Set Manifold Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {S : Set M} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {u : M → V}

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M]

/-- **Bounded sections with bounded derivatives** off a thin set are of local class `L²_1`. -/
theorem IsThin.isLocalJet (hS : IsThin T S) (hu : ∀ x ∉ S, F.IsSmoothAt u x)
    (hb : ∀ K, IsCompact K → ∃ C : ℝ≥0, ∀ x ∈ K, x ∉ S → F.orderSize 1 u x ≤ C) :
    F.IsLocalJet u (F.gradient u) := by
  have hε (k : ℕ) : (0 : ℝ≥0∞) < 2⁻¹ ^ k := ENNReal.pow_pos (by simp) k
  choose η hη hη1 hη0 hA hE using fun k => hS.exists_energy_le (hε k)
  set A : ℕ → Set M := fun k => tsupport fun x => 1 - η k x
  have hAm (k : ℕ) : MeasurableSet (A k) := (isClosed_tsupport _).measurableSet
  have hη2 (k : ℕ) (x : M) : ‖η k x - 1‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hη1 k x).1, (hη1 k x).2]
  have hηA {k : ℕ} {x : M} (hx : x ∉ A k) : η k =ᶠ[𝓝 x] fun _ => 1 :=
    (notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy => (sub_eq_zero.1 hy).symm
  set w : ℕ → M → V := fun k x => η k x • u x
  have hw (k : ℕ) : F.IsSmooth (w k) := MetricBundle.isSmooth_smul_of_eventually (hη k) (hη0 k) hu
  have hwA {k : ℕ} {x : M} (hx : x ∉ A k) : w k =ᶠ[𝓝 x] u := by
    filter_upwards [hηA hx] with y hy
    simp only [w, hy, one_smul]
  have hS0 : ∀ᵐ x ∂T.volume, x ∉ S := measure_eq_zero_iff_ae_notMem.1 hS.measure_eq_zero
  have hev : ∀ᵐ x ∂T.volume, ∀ᶠ k in atTop, x ∉ A k := by
    refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hA))
    rw [ENNReal.tsum_geometric]
    simp
  have hum : AEStronglyMeasurable u T.volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k => (hw k).stronglyMeasurable.aestronglyMeasurable) (hev.mono fun x hx =>
        tendsto_const_nhds.congr' (hx.mono fun k hk => (hwA hk).self_of_nhds.symm))
  have hdm (i : Fin n) : AEStronglyMeasurable (F.deriv i u) T.volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k => ((hw k).stronglyMeasurable_deriv i).aestronglyMeasurable)
      (hev.mono fun x hx => tendsto_const_nhds.congr'
        (hx.mono fun k hk => (MetricBundle.deriv_congr_of_eventuallyEq (hwA hk) i).symm))
  have hSK (K : Set M) (hK : IsCompact K) : ∀ᵐ x ∂T.volume.restrict K, x ∈ K ∧ x ∉ S :=
    (ae_restrict_mem hK.measurableSet).and (ae_restrict_of_ae hS0)
  -- the differences tend to zero
  have key {K : Set M} (hK : IsCompact K) (C : ℝ≥0) {f : ℕ → M → V} {d : ℕ → M → ℝ}
      (hd : ∀ k, ∫⁻ x, ‖d k x‖ₑ ^ 2 ∂T.volume ≤ 2⁻¹ ^ k) (hf : ∀ k, ∀ x ∈ K, x ∉ S → x ∈ A k →
        ‖f k x‖ₑ ≤ C * (‖d k x‖ₑ + 1)) (hf0 : ∀ k, ∀ x ∉ A k, f k x = 0) :
      Tendsto (fun k => eLpNorm (f k) 2 (T.volume.restrict K)) atTop (𝓝 0) := by
    have h1 (k : ℕ) : eLpNorm (f k) 2 (T.volume.restrict K) ^ 2 ≤ C ^ 2 * 4 * 2⁻¹ ^ k := by
      rw [eLpNorm_two_sq]
      calc ∫⁻ x in K, ‖f k x‖ₑ ^ 2 ∂T.volume
        _ ≤ ∫⁻ x in K, C ^ 2 * 2 * (‖d k x‖ₑ ^ 2 + (A k).indicator 1 x) ∂T.volume := by
          refine lintegral_mono_ae ((hSK K hK).mono fun x hx => ?_)
          by_cases hxA : x ∈ A k
          · rw [indicator_of_mem hxA, Pi.one_apply]
            refine (pow_le_pow_left' (hf k x hx.1 hx.2 hxA) 2).trans ?_
            rw [mul_pow, mul_assoc]
            gcongr
            have h := add_sq_le (a := ‖d k x‖₊) (b := 1)
            rw [one_pow] at h
            rw [enorm_eq_nnnorm]
            exact_mod_cast h
          · rw [hf0 k x hxA]
            simp
        _ ≤ ∫⁻ x, C ^ 2 * 2 * (‖d k x‖ₑ ^ 2 + (A k).indicator 1 x) ∂T.volume :=
          setLIntegral_le_lintegral _ _
        _ ≤ C ^ 2 * 4 * 2⁻¹ ^ k := by
          rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_right _
            (measurable_one.indicator (hAm k)), lintegral_indicator_one (hAm k)]
          refine (mul_le_mul_right (add_le_add (hd k) (hA k)) _).trans_eq ?_
          ring
    have h2 : Tendsto (fun k : ℕ => (C : ℝ≥0∞) ^ 2 * 4 * 2⁻¹ ^ k) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp))
        (Or.inr (by finiteness : (C : ℝ≥0∞) ^ 2 * 4 ≠ ⊤))
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    filter_upwards [ENNReal.tendsto_nhds_zero.1 h2 (ε ^ 2) (ENNReal.pow_pos hε 2)] with k hk
    exact (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.1 ((h1 k).trans hk)
  have hmem {K : Set M} (hK : IsCompact K) {C : ℝ≥0} {f : M → V}
      (hf : AEStronglyMeasurable f T.volume) (h : ∀ x ∈ K, x ∉ S → ‖f x‖ₑ ≤ C) :
      MemLp f 2 (T.volume.restrict K) := by
    have : IsFiniteMeasure (T.volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    refine .of_bound hf.restrict C ((hSK K hK).mono fun x hx => ?_)
    exact enorm_le_coe.1 (h x hx.1 hx.2)
  refine ⟨w, hw, fun K hK => ?_, fun i K hK => ?_⟩
  · obtain ⟨C, hC⟩ := hb K hK
    have hd (x) (hx : x ∈ K) (hxS : x ∉ S) : ‖u x‖ₑ ≤ C := by
      refine le_trans ?_ (hC x hx hxS)
      rw [MetricBundle.orderSize_succ]
      exact le_self_add
    refine ⟨fun k => (hw k).memLp_restrict 2 hK, hmem hK hum hd, ?_⟩
    refine key hK C (d := fun _ _ => 0) (fun k => by simp) (fun k x hx hxS hxA => ?_) fun k x hx =>
      sub_eq_zero.2 (hwA hx).self_of_nhds
    · have h1 : w k x - u x = (η k x - 1) • u x := by simp only [w, sub_smul, one_smul]
      rw [Pi.sub_apply, h1, enorm_smul, enorm_zero, zero_add, mul_comm]
      exact mul_le_mul' (hd x hx hxS) (hη2 k x)
  · obtain ⟨C, hC⟩ := hb K hK
    have hd0 (x) (hx : x ∈ K) (hxS : x ∉ S) : ‖u x‖ₑ ≤ C := by
      refine le_trans ?_ (hC x hx hxS)
      rw [MetricBundle.orderSize_succ]
      exact le_self_add
    have hd (x) (hx : x ∈ K) (hxS : x ∉ S) : ‖F.deriv i u x‖ₑ ≤ C := by
      refine le_trans ?_ (hC x hx hxS)
      rw [MetricBundle.orderSize_succ, MetricBundle.orderSize_zero]
      exact (PiLp.enorm_apply_le (F.gradient u x) i).trans le_add_self
    refine ⟨fun k => (hw k).memLp_deriv_restrict 2 i hK, hmem hK (hdm i) hd, ?_⟩
    refine key hK C (hE · i) (fun k x hx hxS hxA => ?_) fun k x hx =>
      sub_eq_zero.2 (MetricBundle.deriv_congr_of_eventuallyEq (hwA hx) i)
    · have h1 : F.deriv i (w k) x - F.deriv i u x =
          frameDeriv T.frame i (η k) x • u x + (η k x - 1) • F.deriv i u x := by
        rw [MetricBundle.deriv_smul ((hη k).mdifferentiableAt (by simp)) (hu x hxS).isDiffAt,
          sub_smul, one_smul]
        abel
      change ‖F.deriv i (w k) x - F.deriv i u x‖ₑ ≤ _
      rw [h1, mul_add, mul_one]
      refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [enorm_smul, mul_comm]
        exact mul_le_mul' (hd0 x hx hxS) le_rfl
      · rw [enorm_smul]
        exact (mul_le_of_le_one_left' (hη2 k x)).trans (hd x hx hxS)

end FurtherProofs.InstantonKnot
