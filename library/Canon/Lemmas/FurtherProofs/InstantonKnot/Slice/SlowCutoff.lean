/-
Cut-offs with small derivatives on manifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.End
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Coclosed
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.SlowCutoff
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Cut-offs with small derivatives

The volume of a manifold with cylindrical ends grows linearly along them.  So there are cut-offs
with compact support whose derivatives tend to zero in `L²`.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_volume_le`: the growth of the volume.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_isSlowCutoff`: the cut-offs.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.IsEndSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {τ : M → ℝ}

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
    exact mul_right_comm _ _ _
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

/-- **Cut-offs with small derivatives** exist on manifolds with cylindrical ends. -/
theorem exists_isSlowCutoff [T2Space M] {T : MetricFrame I M (3 + 1)} {Φ : κ → T.End J}
    (h : IsEndSystem τ Φ) : ∃ χ, T.IsSlowCutoff χ := by
  obtain ⟨C, hC⟩ := h.exists_volume_le
  have h1 : PropertyP.IsExhaustion T.frame τ :=
    ⟨h.contMDiff, h.isCompact_le, h.exists_frameDeriv_le⟩
  obtain ⟨χ, hχ⟩ := h1.exists_isSlowCutoff (G := (⊥ : Subgroup (Equiv.Perm M)))
    (fun g x => by rw [Subsingleton.elim g 1, one_smul]) hC
  exact ⟨χ, hχ.contMDiff, hχ.hasCompactSupport, hχ.abs_le_one, hχ.tendsto, hχ.tendsto_deriv⟩

end FurtherProofs.InstantonKnot.IsEndSystem
