/-
Solutions of small dimension of a regular family which has inner limits.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ParameterSequences

/-!
# Compactness for regular families with inner limits

Solutions up to later and later times on the ends of a four-orbifold may have limits without bubbles
if their dimension is small.  Then the solutions of dimension zero of a regular family have
convergent subsequences, and those of dimension one have subsequences which converge or lose one
trajectory.  Nothing is assumed about the strata of the orbifold.

## Main results

* `FurtherProofs.Orbifold.Family.IsRegularOn.exists_isBrokenLimit_of_hasInnerLimits`: broken
  limits of solutions of small dimension.
* `FurtherProofs.Orbifold.Family.IsRegularOn.breaksAtMostOnce_of_hasInnerLimits`: solutions of
  dimension one.
* `FurtherProofs.Orbifold.Family.IsRegularOn.exists_tendsto_of_hasInnerLimits`: solutions of
  dimension zero.
-/

open scoped Topology ENNReal NNReal
open Set MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Λ]
  [FiniteDimensional ℝ Φ] {P : Family F Λ} {C : Λ → (M → FormSpace) → Φ} {K : Set Λ} {j : ℤ}
  {x : ∀ k, (N k).CriticalClass} {ν : ℕ}

/-- **Sequences of solutions of small dimension** have broken limits without bubbles. -/
theorem Family.IsRegularOn.exists_isBrokenLimit_of_hasInnerLimits (h : P.IsRegularOn W C K j)
    (hj : -1 ≤ j) (hN : ∀ k, (N k).IsMorse) (hL : P.HasInnerLimits W K ν) {d : ℤ}
    (hd : d + finrank ℝ Φ < ν) {ι : Type} {l : Ultrafilter ι} {z : ι → Λ × (M → FormSpace)}
    (hz : ∀ n, z n ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d) ∧ (z n).1 ∈ K)
    {ρ : ι → ℝ} (hρ : Tendsto ρ l atTop) :
    ∃ z' u q, W.IsBrokenLimit (P.problem C) l z x z' u 0 q := by
  obtain ⟨l₀, hl₀, hl⟩ := h.isCompact.ultrafilter_le_nhds (l.map fun n => (z n).1)
    (tendsto_principal.2 (.of_forall fun n => (hz n).2))
  obtain ⟨c₀, c, h₀, -⟩ := h.exists_hasIndices hj hN
  -- the dimension without the condition
  have hz' (n : ι) : z n ∈ (P.problem fun _ _ => ()).solutions
      (W.ofDimension (P.problem fun _ _ => ()) x (d + finrank ℝ Φ)) := by
    have (k : κ) := (hN k).connectedSpace
    have hN' (k : κ) := (hN k).isRegular
    have hs := (hz n).1.1
    have hst := h.isCylindrical.isStraight (z n).1
    obtain ⟨d₁, hd₁, h1⟩ := h₀.exists_hasDimension hN' h.isCylindrical.isAdapted h.isCondition hst
      hs.isField hs.equation_eq_zero (hz n).1.2.1
    obtain ⟨d₂, hd₂, h2⟩ := h₀.exists_hasDimension hN' h.isCylindrical.isAdapted
      (F.theory.isCondition_of_subsingleton fun (_ : Λ) _ => ()) hst hs.isField hs.equation_eq_zero
        (hz n).1.2.1
    obtain rfl := QuaternionBundle.Ends.hasDimension_eq (hz n).1.2.2 hd₁
    have h3 : d₂ = d + finrank ℝ Φ := by
      have h4 : (d₂ : ℝ) = ((d + finrank ℝ Φ : ℤ) : ℝ) := by
        push_cast
        rw [h1, h2, finrank_zero_of_subsingleton (M := Unit)]
        ring
      exact_mod_cast h4
    exact ⟨⟨hs.isField, hs.equation_eq_zero, rfl⟩, (hz n).1.2.1, h3 ▸ hd₂⟩
  obtain ⟨B, u, q, -, -, -, hB, -⟩ := Family.HasInnerLimits.exists_isBrokenLimit
    (fun _ l _ _ _ _ _ _ h => hL l (h ▸ hl₀)) h.isCylindrical hN hl (fun _ => hd) hz' hρ
  obtain ⟨t, ht, h1, h2⟩ := hB.exists_isLimitBefore
  exact ⟨_, u, q, ⟨t, ht, ⟨h1.tendsto_fst, h1.isField, h1.equation_eq_zero, h1.mem_withLimits,
    h1.integrable, h1.tendsto_charge, h1.exists_isNear, h1.exists_isClose⟩, h2⟩, hB.tendsto_charge,
    hB.exists_isClose⟩

/-- **Solutions of dimension one** of a regular family lose at most one trajectory. -/
theorem Family.IsRegularOn.breaksAtMostOnce_of_hasInnerLimits (h : P.IsRegularOn W C K j)
    (hj : -1 ≤ j) (hN : ∀ k, (N k).IsMorse) (hL : P.HasInnerLimits W K ν)
    (hΦ : finrank ℝ Φ + 1 < ν) : W.BreaksAtMostOnce (P.problem C) K x := by
  obtain ⟨c₀, c, -, hg⟩ := h.exists_hasIndices hj hN
  refine hg.breaksAtMostOnce h.isCondition h.isCompact.isClosed hΦ fun z hz => ?_
  obtain ⟨z', u, q, hB⟩ := h.exists_isBrokenLimit_of_hasInnerLimits hj hN hL (d := 1) (by omega) hz
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)
  exact ⟨z', u, 0, q, dvd_zero _, hB⟩

/-- **Solutions of dimension zero** of a regular family have convergent subsequences. -/
theorem Family.IsRegularOn.exists_tendsto_of_hasInnerLimits (h : P.IsRegularOn W C K j)
    (hj : -1 ≤ j) (hN : ∀ k, (N k).IsMorse) (hL : P.HasInnerLimits W K ν) (hΦ : finrank ℝ Φ < ν)
    {z : ℕ → Λ × (M → FormSpace)}
    (hz : ∀ n, z n ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x 0) ∧ (z n).1 ∈ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z' ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x 0),
      z'.1 ∈ K ∧ Tendsto (fun n => (z (φ n)).1) atTop (𝓝 z'.1) ∧ ∀ δ > 0, ∀ᶠ n in atTop,
        ∃ g ∈ F.gaugeGroup, T.IsClose ∅ (F.gaugeTransform g (z (φ n)).2) z'.2 δ := by
  obtain ⟨c₀, c, -, hg⟩ := h.exists_hasIndices hj hN
  refine hg.exists_tendsto h.isCondition h.isCompact.isClosed hΦ (fun z hz => ?_) hz
  obtain ⟨z', u, q, hB⟩ := h.exists_isBrokenLimit_of_hasInnerLimits hj hN hL (d := 0) (by omega) hz
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)
  exact ⟨z', u, 0, q, dvd_zero _, hB⟩

end FurtherProofs.Orbifold
