/-
Cut-offs with small derivatives on orbifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.End
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Coclosed

/-!
# Cut-offs with small derivatives

The volume of an orbifold with cylindrical ends grows linearly along them.  So there are cut-offs
with compact support whose derivatives tend to zero in `L²`.

## Main results

* `FurtherProofs.Orbifold.IsEndSystem.exists_volume_le`: the growth of the volume.
* `FurtherProofs.Orbifold.IsEndSystem.exists_isSlowCutoff`: the cut-offs.
-/

open scoped Topology NNReal
open Set MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {τ : M → ℝ}

omit [I.Boundaryless] in
/-- **Cut-offs with small derivatives** exist if the volume grows linearly. -/
theorem MetricFrame.IsExhaustion.exists_isSlowCutoff [T2Space M] {T : MetricFrame I M n}
    (h : T.IsExhaustion τ) {C : ℝ≥0}
    (hC : ∀ R : ℝ≥0, 1 ≤ R → T.volume {x | τ x ≤ R} ≤ C * R) : ∃ χ, T.IsSlowCutoff χ := by
  obtain ⟨ψ, K, hK, hψ, -, hc, hb, h0, h1⟩ := h.exists_cutoffs
  refine ⟨fun n x => ψ n (τ x), fun n => (hc n).contMDiff, fun n =>
    h.hasCompactSupport_comp (h0 n), fun n x => (hb n x).1, fun x => ?_, fun i => ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (τ x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (h1 n _ (by
      have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      linarith)).symm
  · have hle : ∀ n : ℕ, eLpNorm (T.frameDeriv i fun x => ψ n (τ x)) 2 T.volume ≤
        ENNReal.ofReal (√(2 * C) * K * (√(n + 1))⁻¹) := fun n => by
      set R : ℝ≥0 := 2 * (n + 1) with hR
      have hR1 : 1 ≤ R := by
        rw [hR]
        exact one_le_two.trans (le_mul_of_one_le_right' (le_add_of_nonneg_left zero_le))
      have hRr : (R : ℝ) = 2 * (n + 1) := by simp [hR]
      have hS : IsClosed {x | τ x ≤ R} := isClosed_le h.contMDiff.continuous continuous_const
      have hts : tsupport (fun x => ψ n (τ x)) ⊆ {x | τ x ≤ R} :=
        closure_minimal (fun y (hy : ψ n (τ y) ≠ 0) =>
          not_lt.1 fun h2 => hy (h0 n _ (hRr.symm.trans_le h2.le))) hS
      have hsupp : Function.support (T.frameDeriv i fun x => ψ n (τ x)) ⊆ {x | τ x ≤ R} :=
        fun x hx => by_contra fun hx' =>
          hx (T.frameDeriv_eq_zero_of_notMem_tsupport i fun h2 => hx' (hts h2))
      rw [← eLpNorm_restrict_eq_of_support_subset hsupp]
      refine (eLpNorm_le_of_ae_bound (ae_of_all _ fun x => (hb n x).2 i)).trans ?_
      rw [Measure.restrict_apply_univ]
      refine (mul_le_mul' (ENNReal.rpow_le_rpow (hC R hR1) (by simp)) le_rfl).trans (le_of_eq ?_)
      have hn : (0 : ℝ) < n + 1 := by positivity
      rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg
        (NNReal.coe_nonneg _) (by simp), ← ENNReal.ofReal_mul (by positivity), NNReal.coe_mul, hRr,
        ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow,
        show (C : ℝ) * (2 * (n + 1)) = 2 * C * (n + 1) by ring, Real.sqrt_mul (by positivity)]
      congr 1
      have h2 := Real.mul_self_sqrt hn.le
      field_simp
      rw [sq, h2]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hle
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h2 : Tendsto (fun n : ℕ => (√((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa using h2.const_mul (√(2 * C) * K)

namespace IsEndSystem

/-- **The volume grows linearly** along the ends. -/
theorem exists_volume_le {T : MetricFrame I M (n + 1)} {Φ : κ → T.End J} (h : IsEndSystem τ Φ) :
    ∃ C : ℝ≥0, ∀ R : ℝ≥0, 1 ≤ R → T.volume {x | τ x ≤ R} ≤ C * R := by
  have := Fintype.ofFinite κ
  have hfin (k : κ) : (Φ k).frame.volume univ < ⊤ := isCompact_univ.measure_lt_top
  have h0 : T.volume {x | τ x ≤ 0} < ⊤ := (h.isCompact_le 0).measure_lt_top
  have hk (k : κ) (R : ℝ≥0) : T.volume ((Φ k).map.target ∩ {x | τ x ≤ R}) ≤
      2 * (Φ k).frame.volume univ * R := by
    have h1 : MeasurableSet {x | τ x ≤ R} :=
      (isClosed_le h.contMDiff.continuous continuous_const).measurableSet
    rw [inter_comm, ← Measure.restrict_apply h1, ← (Φ k).isIdentification.map_restrict,
      Measure.map_apply_of_aemeasurable (Φ k).isIdentification.aemeasurable h1,
      MetricFrame.volume_cylinder]
    have h2 : (Φ k).map ⁻¹' {x | τ x ≤ R} ∩ (Φ k).map.source ⊆ Icc (-R : ℝ) R ×ˢ univ :=
      fun p hp => by
        have h3 : (Φ k).sign * p.1 ≤ R := (h.apply_map k p hp.2).symm.trans_le hp.1
        have h4 := ((Φ k).mem_source_map p).1 hp.2
        refine ⟨abs_le.1 ?_, mem_univ _⟩
        rwa [← one_mul |p.1|, ← (Φ k).abs_sign, ← abs_mul, abs_of_pos h4]
    rw [Measure.restrict_apply' (Φ k).map.open_source.measurableSet]
    refine (measure_mono h2).trans_eq ?_
    rw [Measure.prod_prod, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
    ring
  set c := T.volume {x | τ x ≤ 0} + ∑ k, 2 * (Φ k).frame.volume univ
  have hc : c ≠ ⊤ := (ENNReal.add_lt_top.2 ⟨h0, ENNReal.sum_lt_top.2 fun k _ =>
    ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hfin k)⟩).ne
  refine ⟨c.toNNReal, fun R hR => ?_⟩
  have h1 : {x | τ x ≤ R} ⊆ {x | τ x ≤ 0} ∪ ⋃ k, (Φ k).map.target ∩ {x | τ x ≤ R} :=
    fun x hx => by
      rcases le_or_gt (τ x) 0 with h2 | h2
      · exact Or.inl h2
      · rw [← iUnion_inter, h.iUnion_target]
        exact Or.inr ⟨h2, hx⟩
  rw [ENNReal.coe_toNNReal hc, add_mul, Finset.sum_mul]
  refine (measure_mono h1).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · exact le_mul_of_one_le_right' (by exact_mod_cast hR)
  · exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun k _ => hk k R)

/-- **Cut-offs with small derivatives** exist on orbifolds with cylindrical ends. -/
theorem exists_isSlowCutoff [T2Space M] {T : MetricFrame I M (n + 1)} {Φ : κ → T.End J}
    (h : IsEndSystem τ Φ) : ∃ χ, T.IsSlowCutoff χ :=
  let ⟨_, hC⟩ := h.exists_volume_le
  h.isExhaustion.exists_isSlowCutoff hC

end IsEndSystem

end FurtherProofs.Orbifold
