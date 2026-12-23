/-
Sequences of sections over an orbifold which converge in Sobolev norms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SeriesGradient
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SobolevBound

/-!
# Sequences of sections which converge in Sobolev norms

A sequence of smooth sections over a compact orbifold of dimension less than four which is a Cauchy
sequence in the norm of `L²_{m + 2}` is one in the norm of `C^m`.  A uniform Cauchy sequence which
tends to zero in `L²` tends to zero uniformly.  If the first derivatives are a uniform Cauchy
sequence too, they tend to zero with the sections.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.eventually_orderSize_le`
* `FurtherProofs.Orbifold.MetricBundle.eventually_norm_le`
* `FurtherProofs.Orbifold.MetricBundle.eventually_orderSize_one_le`
-/

open scoped ENNReal NNReal Topology
open Set Filter MeasureTheory Module

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {ι : Type*} {l : Filter ι}

/-- **Sections which tend to zero in a Sobolev norm** tend to zero with their derivatives. -/
theorem eventually_orderSize_le [CompactSpace X] {u : ι → X → V} (hu : ∀ i, F.IsSmooth (u i))
    {k : ℕ} (hk : finrank ℝ E < 2 * k) {m : ℕ}
    (h : Tendsto (fun i => ∫⁻ x, F.orderSize (m + k) (u i) x ^ 2 ∂T.volume) l (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ i in l, ∀ x, F.orderSize m (u i) x ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC⟩ := F.exists_orderSize_le_eLpNorm_of_lt (K := univ) (K' := univ) isCompact_univ
    (by simp) hk m
  have h1 := (ENNReal.Tendsto.const_mul (a := C) (h.ennrpow_const (1 / 2))
    (.inr ENNReal.coe_ne_top))
  rw [ENNReal.zero_rpow_of_pos (by norm_num), mul_zero] at h1
  filter_upwards [h1.eventually_le_const (ENNReal.ofReal_pos.2 hε)] with i hi x
  refine (hC _ (hu i) x (mem_univ x)).trans (le_of_eq_of_le ?_ hi)
  rw [Measure.restrict_univ, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero
    ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
  simp [enorm_eq_self]

omit [FiniteDimensional ℝ V] in
/-- **Uniform Cauchy sequences which tend to zero in square mean** tend to zero uniformly. -/
theorem eventually_norm_le {u : ℕ → X → V} (hu : ∀ n, F.IsSmooth (u n))
    (h : ∀ ε > 0, ∀ᶠ p : ℕ × ℕ in atTop, ∀ x, ‖u p.1 x - u p.2 x‖ ≤ ε)
    (h0 : Tendsto (fun n => ∫⁻ x, ‖u n x‖ₑ ^ 2 ∂T.volume) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, ‖u n x‖ ≤ ε := by
  obtain ⟨⟨N, N'⟩, hN⟩ := eventually_atTop.1 (h (ε / 3) (by positivity))
  refine eventually_atTop.2 ⟨N, fun n hn x => ?_⟩
  by_contra! hx
  have hU : IsOpen {y | 2 * ε / 3 < ‖u n y‖} := isOpen_lt continuous_const (hu n).continuous_norm
  have hc : 0 < ENNReal.ofReal (ε / 3) ^ 2 * T.volume {y | 2 * ε / 3 < ‖u n y‖} :=
    ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_pos.2 (by positivity)).ne')
      (hU.measure_pos _ ⟨x, show 2 * ε / 3 < ‖u n x‖ by linarith⟩).ne'
  obtain ⟨m, hm, hm'⟩ := ((h0.eventually_lt_const hc).and (eventually_ge_atTop N')).exists
  refine hm.not_ge ((setLIntegral_const _ _).symm.trans_le ((setLIntegral_mono' hU.measurableSet
    fun y hy => ?_).trans (setLIntegral_le_lintegral _ _)))
  rw [← ofReal_norm]
  refine pow_le_pow_left' (ENNReal.ofReal_le_ofReal ?_) 2
  have h1 := hN (n, m) ⟨hn, hm'⟩ y
  have h2 := norm_sub_norm_le (u n y) (u m y)
  linarith [show 2 * ε / 3 < ‖u n y‖ from hy]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] in
/-- **The derivative is closable**: sections which tend to zero and are a Cauchy sequence with their
first derivatives tend to zero with them. -/
theorem eventually_orderSize_one_le {u : ℕ → X → V} (hu : ∀ n, F.IsSmooth (u n))
    (h : ∀ ε > 0, ∀ᶠ p : ℕ × ℕ in atTop, ∀ x, F.orderSize 1 (u p.1 - u p.2) x ≤ ENNReal.ofReal ε)
    (h0 : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, F.orderSize 1 (u n) x ≤ ENNReal.ofReal ε := by
  obtain ⟨c, hc, hcε⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.ofReal_pos.2 hε).ne' ℕ
  have h1 (i : ℕ) : ∃ N, ∀ p ≥ N, ∀ q ≥ N, ∀ x, F.orderSize 1 (u p - u q) x ≤ c i := by
    obtain ⟨⟨a, b⟩, hab⟩ := eventually_atTop.1 (h (c i) (hc i))
    refine ⟨a ⊔ b, fun p hp q hq x => (hab (p, q) ⟨le_sup_left.trans hp, le_sup_right.trans hq⟩
      x).trans_eq ENNReal.ofReal_coe_nnreal⟩
  choose N hN using h1
  refine eventually_atTop.2 ⟨N 0, fun n hn x => ?_⟩
  set m : ℕ → ℕ := fun i => (n + i) ⊔ partialSups N i
  have hm0 : m 0 = n := by simpa [m] using hn
  have hm : Tendsto m atTop atTop := tendsto_atTop_mono (fun i => le_sup_of_le_left
    (Nat.le_add_left i n)) tendsto_id
  set w : ℕ → X → V := fun i => u (m i) - u (m (i + 1))
  have hw (i : ℕ) (y : X) : F.orderSize 1 (w i) y ≤ c i :=
    hN i _ (le_sup_of_le_right (le_partialSups N i)) _
      (le_sup_of_le_right (le_partialSups_of_le N i.le_succ)) y
  have hs : ∑' i, (c i : ℝ≥0∞) ≠ ⊤ := (hcε.trans_le le_top).ne
  have hsum (y : X) : HasSum (fun i => w i y) (u n y) := by
    have h2 : Summable fun i => w i y := by
      refine .of_norm_bounded (ENNReal.summable_toReal hs) fun i => ?_
      have h3 := (F.enorm_le_orderSize 1 (w i) y).trans (hw i y)
      rwa [enorm_le_coe] at h3
    refine h2.hasSum_iff_tendsto_nat.2 ?_
    have h3 (k : ℕ) : ∑ i ∈ Finset.range k, w i y = u n y - u (m k) y := by
      simpa [w, hm0] using Finset.sum_range_sub' (fun i => u (m i) y) k
    simp only [h3]
    simpa using tendsto_const_nhds.sub ((h0 y).comp hm)
  have hg := hasSum_gradient (u := w) (fun i => (hu (m i)).sub (hu (m (i + 1)))) hs
    (.of_forall fun y i => hw i y) (x := x)
  rw [show (fun y => ∑' i, w i y) = u n from funext fun y => (hsum y).tsum_eq] at hg
  calc F.orderSize 1 (u n) x = ‖∑' i, w i x‖ₑ + ‖∑' i, F.gradient (w i) x‖ₑ := by
        rw [(hsum x).tsum_eq, hg.tsum_eq, orderSize_succ, orderSize_zero]
    _ ≤ ∑' i, ‖w i x‖ₑ + ∑' i, ‖F.gradient (w i) x‖ₑ :=
        add_le_add enorm_tsum_le_tsum_enorm enorm_tsum_le_tsum_enorm
    _ = ∑' i, F.orderSize 1 (w i) x := ENNReal.tsum_add.symm
    _ ≤ ENNReal.ofReal ε := (ENNReal.tsum_le_tsum fun i => hw i x).trans hcε.le

end FurtherProofs.Orbifold.MetricBundle
