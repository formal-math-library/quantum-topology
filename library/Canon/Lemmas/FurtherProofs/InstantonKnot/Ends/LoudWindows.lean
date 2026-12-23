/-
Solutions with bounded energy have few windows with much energy.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LimitsBefore

/-!
# Loud windows

The ends of a four-manifold are cut into windows of length one.  Connections with bounded energy
have much energy in a bounded number of these windows only.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isQuietBefore`
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasRegularLimits.exists_isQuietOff`
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

/-- **Connections with bounded energy have few loud windows** before the time `t` of some ends. -/
theorem exists_isQuietBefore [Countable κ] (W : F.Ends N ε) (C : ℝ≥0) {e : ℝ≥0∞} (he : 0 < e) :
    ∃ m : ℕ, ∀ (Z : Set κ) (t : ℝ) (A : M → FormSpace),
      ∫⁻ x in W.beforeOn Z t, F.endDensity W.time A x ∂T.volume ≤ C → ∃ S : Finset (κ × ℕ),
        S.card ≤ m ∧ W.IsQuietBefore Z t A S e ∧ ∀ p ∈ S, e <
          ∫⁻ x in W.piece p.1 (Ico p.2 (p.2 + 1)) ∩ W.beforeOn Z t,
            F.endDensity W.time A x ∂T.volume := by
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top (ENNReal.coe_ne_top (r := C)) he.ne')
  let w (p : κ × ℕ) : Set M := W.piece p.1 (Ico p.2 (p.2 + 1))
  have hw (p : κ × ℕ) : MeasurableSet (w p) := (W.endAt p.1).map.open_target.measurableSet.inter
    (W.isEndSystem.contMDiff.continuous.measurable measurableSet_Ico)
  have hd : Pairwise (Function.onFun Disjoint w) := fun p q hpq => by
    rcases eq_or_ne p.1 q.1 with h | h
    · refine disjoint_left.2 fun x hx hx' => hpq (Prod.ext h ?_)
      have h2 : ⌊W.time x⌋ = p.2 := Int.floor_eq_iff.2 (by exact_mod_cast hx.2)
      have h3 : ⌊W.time x⌋ = q.2 := Int.floor_eq_iff.2 (by exact_mod_cast hx'.2)
      exact_mod_cast h2.symm.trans h3
    · exact (W.isEndSystem.disjoint h).mono inter_subset_left inter_subset_left
  refine ⟨m, fun Z t A hA => ?_⟩
  have h1 (p : κ × ℕ) : ∫⁻ x in w p ∩ W.beforeOn Z t, F.endDensity W.time A x ∂T.volume =
      ∫⁻ x in w p, F.endDensity W.time A x ∂T.volume.restrict (W.beforeOn Z t) := by
    rw [Measure.restrict_restrict (hw p)]
  obtain ⟨hf, h2⟩ := ENNReal.finset_card_const_le_le_of_tsum_le ENNReal.coe_ne_top
    ((lintegral_iUnion (μ := T.volume.restrict (W.beforeOn Z t)) hw hd
      (F.endDensity W.time A)).symm.trans_le ((setLIntegral_le_lintegral _ _).trans hA)) he.ne'
  classical
  refine ⟨hf.toFinset.filter fun p => e < ∫⁻ x in w p ∩ W.beforeOn Z t,
    F.endDensity W.time A x ∂T.volume, ?_, fun k j h => ?_, fun p hp => (Finset.mem_filter.1 hp).2⟩
  · exact (Finset.card_filter_le _ _).trans (by exact_mod_cast h2.trans hm.le)
  · by_contra! h'
    exact h (Finset.mem_filter.2 ⟨hf.mem_toFinset.2 (h'.trans_eq (h1 (k, j))).le, h'⟩)

/-- **Solutions with bounded energy have few loud windows.** -/
theorem HasRegularLimits.exists_isQuietOff [J.Boundaryless] [Countable κ] {P : Perturbation F}
    {K : Set (M → FormSpace)} (hK : W.HasRegularLimits P K) {e : ℝ≥0∞} (he : 0 < e) :
    ∃ m : ℕ, ∀ A ∈ K, ∃ S : Finset (κ × ℕ), S.card ≤ m ∧ W.IsQuietOff A S e ∧
      ∀ p ∈ S, e < ∫⁻ x in W.piece p.1 (Ico p.2 (p.2 + 1)), F.endDensity W.time A x ∂T.volume := by
  obtain ⟨C, hC⟩ := hK.exists_lintegral_le
  obtain ⟨m, hm⟩ := W.exists_isQuietBefore C he
  refine ⟨m, fun A hA => ?_⟩
  simpa [IsQuietBefore, IsQuietOff] using hm ∅ 0 A (by simpa using hC A hA)

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
