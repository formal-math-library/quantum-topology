/-
Inner limits over four-orbifolds all of whose strata reach the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.NearUntil
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.OnePiece
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.RegularFamilies

/-!
# Inner limits if all strata reach the ends

If each component of a stratum of a four-orbifold has an end, bubbles do not change the bundle.
Then solutions up to later and later times have a limit on the given bundle, and if there are
bubbles, their charge is larger than that of the limit.

## Main results

* `FurtherProofs.Orbifold.Family.IsCylindrical.hasInnerLimits`
* `FurtherProofs.Orbifold.Family.IsRegularOn.hasInnerLimits`: regular families.
-/

open Set Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ]
  {N : κ → SliceDatum J} [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} {W : F.Ends N ε}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ}
  {ν : ℕ}

/-- **Inner limits if all strata reach the ends.** -/
theorem Family.IsCylindrical.hasInnerLimits (hM : HasIndexStep ν I M) (hP : P.IsCylindrical W)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) {U : Set Λ} (hU : P.HasDimensionsFrom W U 0) :
    P.HasInnerLimits W U ν := by
  intro ι l z t l₀ u q c₀ hl₀ hl hz h0 hq h₀
  obtain ⟨u', B, m, hνm, hB⟩ := hP.isAdapted.exists_isLimitBefore (C := fun _ _ => ()) hM hW hN hl
    hq.tendsto hz h0 hq.exists_lintegral_le fun δ hδ => hq.exists_lintegral_lt_le hδ
  obtain ⟨rfl, rfl⟩ := hq.eq_of_isLimitBefore hN hB
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact .inl ⟨B, hB⟩
  · have h1 := hU.le_add hN hP h₀ (z := (l₀, B)) hl₀ hB.isField hB.equation_eq_zero
      hB.mem_withLimits
    have h3 : (ν : ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd hm hνm
    right
    push_cast at h1
    linarith

omit [∀ k, ConnectedSpace (N k).Slice] in
/-- **Inner limits of regular families**, if all strata reach the ends. -/
theorem Family.IsRegularOn.hasInnerLimits {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    {C : Λ → (M → FormSpace) → Φ} {K : Set Λ} {j : ℤ} (h : P.IsRegularOn W C K j)
    (hN : ∀ k, (N k).IsMorse) (hM : HasIndexStep ν I M)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) :
    P.HasInnerLimits W K ν :=
  have (k : κ) := (hN k).connectedSpace
  h.isCylindrical.hasInnerLimits hM hW (fun k => (hN k).isRegular) fun x _ _ hz hK =>
    not_lt.1 fun hd => hd.not_ge ((h.isRegularTo_neg x).nonneg ⟨hz.1, hz.2.1, hK⟩ hz.2.2
      (Int.le_sub_one_of_lt hd))

end FurtherProofs.Orbifold
