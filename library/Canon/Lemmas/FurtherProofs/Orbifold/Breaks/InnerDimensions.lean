/-
The dimensions of solutions on a four-orbifold up to later and later times.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.AtMostOnce
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.NearUntil
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Dimensions of inner limits

Let the solutions of a family of equations up to later and later times have limits without bubbles
if their dimension is small, that is, the number which the charges and the classes give.  Then this
is so for the problem with conditions as well, and the number is the dimension of the limit.

## Main results

* `FurtherProofs.Orbifold.Family.HasInnerLimits.exists_isLimitBefore`: the limit.
-/

open scoped Topology
open Set Filter Module
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} {W : F.Ends N ε} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {P : Family F Λ} {C : Λ → (M → FormSpace) → Φ} {K : Set Λ} {ν : ℕ} {ι : Type}
  {l : Ultrafilter ι} {z : ι → Λ × (M → FormSpace)} {t : ι → ℝ} {l₀ : Λ}
  {u : ∀ k, (N k).CriticalClass} {q : ℝ} {c₀ : (∀ k, (N k).CriticalClass) → ℝ}
  {c : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℝ}

/-- **Solutions of small dimension** with conditions have limits without bubbles. -/
theorem Family.HasInnerLimits.exists_isLimitBefore
    (hL : P.HasInnerLimits W K ν)
    (hN : ∀ k, (N k).term.IsRegular) (h₀ : W.HasIndices P.fixedTerm c₀)
    (hg : W.IsGrading (P.problem C) K (fun x => c₀ x + finrank ℝ Λ - finrank ℝ Φ) c) (hl₀ : l₀ ∈ K)
    (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀)) (hz : ∀ n, F.IsConnection (z n).2)
    (h0 : ∀ r, ∀ᶠ n in l, ∀ x, W.time x < t n + r → (P.problem C).equation (z n) x = 0)
    (hq : W.IsNearUntil l (fun n => (z n).2) t u q)
    (hν : 4 * q + (c₀ u + finrank ℝ Λ - finrank ℝ Φ) + finrank ℝ Φ < ν) :
    ∃ B, W.IsLimitBefore (P.problem C) l z t (l₀, B) u 0 ∧ ∃ d : ℤ,
      (P.problem C).HasDimension (l₀, B) d ∧ d = 4 * q + (c₀ u + finrank ℝ Λ - finrank ℝ Φ) ∧
        -(finrank ℝ Φ : ℤ) ≤ d ∧ (C l₀ B = 0 → 0 ≤ d) := by
  obtain ⟨B, hB⟩ := (hL l hl₀ hl hz h0 hq h₀).resolve_right (not_le.2 (by linarith))
  refine ⟨B, ⟨hB.tendsto_fst, hB.isField, hB.equation_eq_zero, hB.mem_withLimits, hB.integrable,
    hB.tendsto_charge, hB.exists_isNear, hB.exists_isClose⟩, ?_⟩
  by_contra hG
  obtain ⟨d, hd, hdq, h1, h2⟩ := hg.exists_int (z := (l₀, B)) hl₀ hB.isField hB.equation_eq_zero
    hB.mem_withLimits
  have h3 := (hq.eq_of_isLimitBefore hN hB).2
  rw [Nat.cast_zero, zero_div, add_zero] at h3
  exact hG ⟨d, hd, by rw [hdq, h3], h1, h2⟩

end FurtherProofs.Orbifold
