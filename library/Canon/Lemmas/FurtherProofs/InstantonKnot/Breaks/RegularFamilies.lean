/-
Solutions of small dimension of a regular family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.AtMostOnce
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.BrokenLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Dimensions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.RegularFamily

/-!
# Compactness for regular families

The solutions of dimension zero of a regular family have convergent subsequences, and those of
dimension one have subsequences which converge or lose one trajectory.

## Main results

* `FurtherProofs.InstantonKnot.Family.IsRegularOn.exists_hasIndices`: the dimensions are given by
  the charges and the limits.
* `FurtherProofs.InstantonKnot.Family.IsRegularOn.exists_tendsto`: solutions of dimension zero.
* `FurtherProofs.InstantonKnot.Family.IsRegularOn.breaksAtMostOnce`: solutions of dimension one.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- **The dimensions of the trajectories** over a regular slice. -/
theorem SliceDatum.IsMorse.isGrading {N : SliceDatum J} (hN : N.IsMorse) (hE' : finrank ℝ E' = 3)
    {c : N.CriticalClass → N.CriticalClass → ℝ}
    (h : N.cylinder.HasIndices N.perturbation fun z => c (z (.inl 0)) (z (.inr 0)))
    (hadd : ∀ s t u, c s t + c t u = c s u) : N.IsGrading c := by
  have := hN.connectedSpace
  refine SliceDatum.isGrading hE' hN.isRegular h hadd fun {B x d} hd hB hs hBd => ?_
  have h1 := hN.isRegularTo (x (.inl 0)) (x (.inr 0))
  have h2 : B ∈ N.cylinder.between (fun _ => x (.inl 0)) fun _ => x (.inr 0) := by
    convert hB using 1
    refine congrArg N.cylinder.withLimits (funext fun k => ?_)
    rcases k with k | k <;> obtain rfl := Subsingleton.elim k 0 <;> rfl
  obtain rfl : d = 0 := le_antisymm hd (h1.nonneg ⟨hs, h2⟩ hBd hd)
  exact h1.isRegular ⟨hs, h2⟩ hBd le_rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
  {P : Family F Λ} {C : Λ → (M → FormSpace) → Φ} {U K : Set Λ} {j : ℤ}

/-- The solutions with the condition `C` and with parameters in the compact set `K` are regular up
to the dimension `j`, and without the condition there are none of negative dimension. -/
structure Family.IsRegularOn (P : Family F Λ) (W : F.Ends N ε) (C : Λ → (M → FormSpace) → Φ)
    (K : Set Λ) (j : ℤ) : Prop where
  isCylindrical : P.IsCylindrical W
  isCondition : F.theory.IsCondition C
  isCompact : IsCompact K
  isRegularTo (x : ∀ k, (N k).CriticalClass) :
    (P.problem C).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ K} j
  isRegularTo_neg (x : ∀ k, (N k).CriticalClass) :
    (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ K} (-1)

omit [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] in
theorem Family.IsRegularOver.isRegularOn (h : P.IsRegularOver W C U j) :
    P.IsRegularOn W C (closure U) j :=
  ⟨h.isCylindrical, h.isCondition, h.isCompact_closure, h.isRegularTo, h.isRegularTo_neg⟩

/-- **The dimensions of the solutions** of a regular family are given by the indices. -/
theorem Family.IsRegularOn.exists_hasIndices (h : P.IsRegularOn W C K j) (hj : -1 ≤ j)
    (hN : ∀ k, (N k).IsMorse) (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hΦ : finrank ℝ Φ ≤ 6) : ∃ c₀ c, W.HasIndices P.fixedTerm c₀ ∧
      W.IsGrading (P.problem C) K (fun x => c₀ x + finrank ℝ Λ - finrank ℝ Φ) c := by
  have (k : κ) := (hN k).connectedSpace
  have hN' (k : κ) := (hN k).isRegular
  obtain ⟨c₀, c, h₀, hc, hadd, hadd₀⟩ := QuaternionBundle.Ends.exists_hasIndices hE hE' W hN'
    h.isCylindrical.isAdapted (Q := fun k => (N k).perturbation) fun k => ⟨0, fun i A _ t y _ => by
      rcases i with i | i <;> exact one_smul ℝ _⟩
  refine ⟨c₀, c, h₀, W.isGrading hN' h.isCylindrical.isAdapted h.isCondition
    (fun l _ => h.isCylindrical.posDef l) h₀ (fun k => (hN k).isGrading hE' (hc k) (hadd k)) hadd₀
      fun {z x d} hz hA he hx hd => ⟨?_, fun hC => ?_⟩⟩
  · obtain ⟨d₁, hd₁, h1⟩ := h₀.exists_hasDimension hN' h.isCylindrical.isAdapted
      h.isCondition (h.isCylindrical.posDef z.1) hA he hx
    obtain ⟨d₂, hd₂, h2⟩ := h₀.exists_hasDimension hN' h.isCylindrical.isAdapted
      (F.theory.isCondition_of_subsingleton fun (_ : Λ) _ => ()) (h.isCylindrical.posDef z.1) hA he
        hx
    obtain rfl := QuaternionBundle.Ends.hasDimension_eq hd hd₁
    have h3 : 0 ≤ d₂ := by
      by_contra h3
      exact h3 ((h.isRegularTo_neg x).nonneg ⟨⟨hA, he, rfl⟩, hx, hz⟩ hd₂ (by omega))
    have h4 : (d : ℝ) = ((d₂ - finrank ℝ Φ : ℤ) : ℝ) := by
      push_cast
      rw [h1, h2, finrank_zero_of_subsingleton (M := Unit), Nat.cast_zero, sub_zero]
    have h5 : d = d₂ - finrank ℝ Φ := by exact_mod_cast h4
    omega
  · rcases le_or_gt d j with h1 | h1
    · exact (h.isRegularTo x).nonneg ⟨⟨hA, he, hC⟩, hx, hz⟩ hd h1
    · omega

variable {x : ∀ k, (N k).CriticalClass}

omit [FiniteDimensional ℝ Φ] in
/-- **Sequences of solutions** of one dimension have broken limits. -/
private theorem Family.IsRegularOn.exists_isBrokenLimit (h : P.IsRegularOn W C K j)
    (hN : ∀ k, (N k).IsMorse)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {c₀ : (∀ k, (N k).CriticalClass) → ℝ} {c : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℝ}
    (hg : W.IsGrading (P.problem C) K c₀ c) {d : ℤ} {z : ℕ → Λ × (M → FormSpace)}
    (hz : ∀ n, z n ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d) ∧
      (z n).1 ∈ K) :
    ∃ z' u m q, W.IsBrokenLimit (P.problem C) (hyperfilter ℕ) z x z' u m q := by
  have (k : κ) := (hN k).connectedSpace
  have hf (n : ℕ) : F.theory.IsField (z n).2 := (hz n).1.1.isField
  have he (n : ℕ) : (P.problem C).equation (z n) = 0 := (hz n).1.1.equation_eq_zero
  have hx (n : ℕ) : (z n).2 ∈ W.withLimits x := (hz n).1.2.1
  obtain ⟨l₀, -, hl⟩ := h.isCompact.ultrafilter_le_nhds
    ((hyperfilter ℕ).map fun n => (z n).1) (tendsto_principal.2 (.of_forall fun n => (hz n).2))
  have hq (n : ℕ) : F.charge (z n).2 ≤ (d - c₀ x) / 8 := by
    obtain ⟨d', hd', h1, -⟩ := hg.exists_int (hz n).2 (hf n) (he n) (hx n)
    rw [QuaternionBundle.Ends.hasDimension_eq (hz n).1.2.2 hd', h1]
    linarith
  obtain ⟨B, u, m, q, hB⟩ := h.isCylindrical.isAdapted.exists_isBrokenLimit (C := C) hW
    (fun k => (hN k).isRegular) (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop) hl
    hf he hx ⟨_, hq⟩
  exact ⟨_, u, m, q, hB⟩

/-- **Solutions of dimension zero** of a regular family have convergent subsequences. -/
theorem Family.IsRegularOn.exists_tendsto (h : P.IsRegularOn W C K j) (hj : -1 ≤ j)
    (hN : ∀ k, (N k).IsMorse) (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3) (hΦ : finrank ℝ Φ ≤ 6)
    {z : ℕ → Λ × (M → FormSpace)}
    (hz : ∀ n, z n ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x 0) ∧
      (z n).1 ∈ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z' ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x 0),
      z'.1 ∈ K ∧ Tendsto (fun n => (z (φ n)).1) atTop (𝓝 z'.1) ∧ ∀ δ > 0, ∀ᶠ n in atTop,
        ∃ g ∈ F.gaugeGroup, T.IsClose ∅ (F.gaugeTransform g (z (φ n)).2) z'.2 δ := by
  obtain ⟨c₀, c, -, hg⟩ := h.exists_hasIndices hj hN hE hE' hΦ
  exact hg.exists_tendsto h.isCondition h.isCompact.isClosed
    (fun z hz => h.exists_isBrokenLimit hN hW hg hz) hz

/-- **Solutions of dimension one** of a regular family lose at most one trajectory. -/
theorem Family.IsRegularOn.breaksAtMostOnce (h : P.IsRegularOn W C K j) (hj : -1 ≤ j)
    (hN : ∀ k, (N k).IsMorse) (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3) (hΦ : finrank ℝ Φ ≤ 6) :
    W.BreaksAtMostOnce (P.problem C) K x := by
  obtain ⟨c₀, c, -, hg⟩ := h.exists_hasIndices hj hN hE hE' hΦ
  exact hg.breaksAtMostOnce h.isCondition h.isCompact.isClosed fun z hz =>
    h.exists_isBrokenLimit hN hW hg hz

end FurtherProofs.InstantonKnot
