/-
Finitely many monopoles of dimension zero.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FiniteClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.AtMostOnce
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.BoundaryFormula

/-!
# Finitely many monopoles of dimension zero

If the monopoles of dimension at most zero on a four-manifold with ends are regular, then a sequence
of monopoles of dimension zero loses no trajectory.  So those with given limits have finitely many
classes.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularEnds.exists_tendsto_of_isRegularTo`:
  sequences of monopoles of dimension zero converge.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsRegularOver.finite_quotient`: finitely many
  classes.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory MonopoleFloer Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] {P : S.Family Λ} {C : Λ → (M → PairSpace) → Φ}

/-- **Monopoles of dimension zero** converge after gauge transformations. -/
theorem HasRegularEnds.exists_tendsto_of_isRegularTo (hP : P.HasRegularEnds W C) {K : Set Λ}
    (hK : IsCompact K)
    (hr : ∀ s, (P.problem C).IsRegularTo {z | z.2 ∈ withLimits W.toEnd s ∧ z.1 ∈ K} 0)
    {x : ∀ k, (N k).CriticalClass} {z : ℕ → Λ × (M → PairSpace)}
    (hz : ∀ n, z n ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x 0) ∧ (z n).1 ∈ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z' ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x 0),
      z'.1 ∈ K ∧ Tendsto (fun n => (z (φ n)).1) atTop (𝓝 z'.1) ∧ ∀ δ : ℝ≥0∞, 0 < δ →
        ∀ᶠ n in atTop, ∃ v, IsGaugeEquivalent T (z (φ n)).2 v ∧ S.distance v z'.2 ≤ δ := by
  have := Fintype.ofFinite κ
  obtain ⟨φ, l₀, g, a, t₀, m, hφ, hl, hg, h⟩ := hP.exists_isBrokenLimit hK hz
  obtain ⟨s, p, hs, hp⟩ := h.exists_classes hP (fun n => (hz (φ n)).1) hl hg
  have hl₀ : l₀ ∈ K := hK.isClosed.mem_of_tendsto hl (.of_forall fun n => (hz _).2)
  choose hp hps hpx using hp
  choose y τ w hp using hp
  -- the flows of the lost trajectories
  have hf (k : κ) : (W.toEnd k).flow (p k (Fin.last _)) (p k 1) ≤ -(m k : ℤ) := by
    have h1 := End.flow_add (e := W.toEnd k) ((hp k).isSmoothField (Fin.last _))
      ((hp k).isSmoothField 1) ((hp k).isSmoothField (Fin.last _))
    have h2 : (m k : ℤ) ≤ (W.toEnd k).flow (p k 1) (p k (Fin.last _)) :=
      (hp k).le_flow (hP.isRegular k) ((hp k).isGenerator (hP.isRegular k)
        (fun _ => (hps k).isGenerator.mem_allowed) fun _ => (hpx k).isGenerator.mem_allowed)
          (Fin.last _)
    rw [End.flow_self ((hp k).isSmoothField _)] at h1
    linarith
  rw [zero_add, finsum_eq_sum_of_fintype] at hs
  have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hf k
  rw [Finset.sum_neg_distrib] at h1
  have h2 : 0 ≤ ∑ k, (m k : ℤ) := Finset.sum_nonneg fun k _ => Nat.cast_nonneg _
  have h3 := (hr s).nonneg ⟨hs.1, hs.2.1, hl₀⟩ hs.2.2 (by linarith)
  have h0 (k : κ) : m k = 0 := by
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Nat.cast_nonneg (m k)).1
      (h2.antisymm' (by linarith)) k (Finset.mem_univ k)
    exact_mod_cast h4
  have hsx : s = x := funext fun k => by
    have h4 : Fin.last (m k + 1) = 1 := Fin.ext (by simp [h0 k])
    exact (hps k).eq (h4 ▸ hpx k)
  refine ⟨φ, hφ, (l₀, a), hsx ▸ ?_, hl₀, hl, fun δ hδ => ?_⟩
  · rwa [show ∑ k, (W.toEnd k).flow (p k (Fin.last _)) (p k 1) = 0 by linarith] at hs
  · have hus (n : ℕ) : S.pairs.IsSmooth (gauge T (g n) (z (φ n)).2) :=
      isSmooth_gauge (hz (φ n)).1.1.isField.1 (hg.contMDiff n) (hg.norm_eq_one n)
    have hzu (n : ℕ) : IsGaugeEquivalent T (z (φ n)).2 (gauge T (g n) (z (φ n)).2) :=
      ⟨g n, hg.contMDiff n, hg.norm_eq_one n, rfl⟩
    filter_upwards [h.eventually_exists_distance_le hP.isRegular hus
      (fun n => (hzu n).mem_withLimits (hz (φ n)).1.2.1) h0 hδ] with n ⟨v, hv, hvδ⟩
    exact ⟨v, (equivalence_isGaugeEquivalent T).trans (hzu n) hv, hvδ⟩

/-- **Finitely many monopoles of dimension zero** with given limits. -/
theorem IsRegularOver.finite_quotient (hE : finrank ℝ E = 4) {U : Set Λ}
    (h : P.IsRegularOver W C U 0) (x : ∀ k, (N k).CriticalClass)
    (hs : HasSecondSlices (P.problem C) {z | z ∈ W.ofDimension (P.problem C) x 0 ∧ z.1 ∈ U}) :
    Finite (Quotient ((P.problem C).setoid
      {z | z ∈ W.ofDimension (P.problem C) x 0 ∧ z.1 ∈ closure U})) := by
  have hP := h.hasRegularEnds
  set Q := P.problem C
  let K : Set (Λ × (M → PairSpace)) := {z | z ∈ W.ofDimension Q x 0 ∧ z.1 ∈ U}
  let L : Set (Λ × (M → PairSpace)) := {z | z ∈ W.ofDimension Q x 0 ∧ z.1 ∈ closure U}
  have : Q.IsInvariant K := W.isInvariant_ofDimension hP.isCondition x 0 _
  have hK {z} (hz : z ∈ Q.solutions L) : z ∈ Q.solutions K := ⟨hz.1, hz.2.1, by
    by_contra h1
    refine h.notMem_frontier x z ⟨hz.1, hz.2.1⟩ ?_
    rw [h.isOpen.frontier_eq]
    exact ⟨hz.2.2, h1⟩⟩
  let K' := K ∩ {z | S.pairs.IsBounded z.2}
  have h1 : Finite (Quotient (Q.setoid K')) := by
    have h2 := Ends.hasSlices_problem hE hP.toHasRegularSlices hs
    refine h2.finite_quotient (fun y => ?_) fun z hz =>
      (h.isRegularTo x).isRegular ⟨hz.1, hz.2.1.1.1, subset_closure hz.2.1.2⟩ hz.2.1.1.2 le_rfl
    obtain ⟨φ, hφ, z', hz', hzK, hl, h1⟩ := hP.exists_tendsto_of_isRegularTo h.isCompact_closure
      h.isRegularTo (x := x) (z := fun n => boundedPair (y n)) fun n =>
        ⟨⟨(y n).1.isSolution, (y n).1.mem.1⟩, subset_closure (y n).1.mem.2⟩
    obtain ⟨z₀, g, hg⟩ := Ends.exists_tendsto_boundedPair (y := y ∘ φ) hE
      hP.toHasRegularSlices hs (hK ⟨hz'.1, hz'.2, hzK⟩) hl fun δ hδ => h1 δ hδ
    exact ⟨z₀, φ, g, hφ, hg⟩
  have h2 (c : Quotient (Q.setoid L)) : ∃ w, IsGaugeEquivalent T c.out.1.2 w ∧
      (c.out.1.1, w) ∈ Q.solutions K' := by
    obtain ⟨w, hw, hwb⟩ := W.exists_isBounded hP.toHasRegularSlices c.out.2.1
    have h3 := Problem.IsInvariant.mem_solutions (hK c.out.2)
      ⟨hwb.isSmooth, hwb.exists_bound.imp fun C hC x => (hC x).1⟩ hw
    exact ⟨w, hw, h3.1, h3.2, hwb⟩
  choose w hw hwK using h2
  refine .of_injective (fun c => (⟦⟨_, hwK c⟩⟧ : Quotient (Q.setoid K'))) fun c c' h => ?_
  obtain ⟨h3, h4⟩ := Quotient.exact (s := Q.setoid K') h
  rw [← c.out_eq, ← c'.out_eq]
  exact Quotient.sound (s := Q.setoid L) ⟨h3, S.theory.equivalence.trans
    (S.theory.equivalence.trans (hw c) h4) (S.theory.equivalence.symm (hw c'))⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Family
