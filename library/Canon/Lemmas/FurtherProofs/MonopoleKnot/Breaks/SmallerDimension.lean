/-
Limits of monopoles of one dimension.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.AtMostOnce
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.LostFlow

/-!
# Limits of monopoles of one dimension

Monopoles of one dimension on a four-manifold with ends, with parameters in a compact set, converge
after gauge transformations, or they lose trajectories at the ends.  Then the limit has a smaller
dimension, but not much smaller.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularEnds.exists_isBrokenLimit_le`: the
  broken limit.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularEnds.exists_limit`: the limit.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularEnds.eventually_notMem_solutions`:
  dimensions without monopoles.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularSlices.hasDimension`: the dimension in
  another family.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory MonopoleFloer Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}
  {Λ Ψ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ]
  [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Ψ] {P : S.Family Λ} {C : Λ → (M → PairSpace) → Ψ}

/-- **Monopoles of one dimension** have a broken limit of at most the same dimension.  If it has the
same dimension, they lose no trajectory. -/
theorem Family.HasRegularEnds.exists_isBrokenLimit_le (hP : P.HasRegularEnds W C) {K : Set Λ}
    (hK : IsCompact K) {B : κ → ℕ} (hB : ∀ k, (N k).IsFlowBound (B k))
    {x : ∀ k, (N k).CriticalClass} {d : ℤ} {z : ℕ → Λ × (M → PairSpace)}
    (hz : ∀ n, z n ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d) ∧ (z n).1 ∈ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z' g t₀ m s d', Tendsto (fun n => (z (φ n)).1) atTop (𝓝 z'.1) ∧
      S.TendstoGauge (fun n => (z (φ n)).2) g z'.2 ∧
      W.IsBrokenLimit t₀ (fun n => gauge T (g n) (z (φ n)).2) z'.2 m ∧
      z' ∈ (P.problem C).solutions (W.ofDimension (P.problem C) s d') ∧ d - ∑ k, (B k : ℤ) ≤ d' ∧
      d' ≤ d ∧ (d' = d → s = x ∧ ∀ k, m k = 0) := by
  obtain ⟨φ, l₀, g, a, t₀, m, hφ, hl, hg, h⟩ := hP.exists_isBrokenLimit hK hz
  obtain ⟨s, p, hs, hp⟩ := h.exists_classes hP (fun n => (hz (φ n)).1) hl hg
  choose hp hps hpx using hp
  choose y τ w hp using hp
  set f : κ → ℤ := fun k => (W.toEnd k).flow (p k 1) (p k (Fin.last _))
  have hpg (k : κ) := (hp k).isGenerator (hP.isRegular k)
    (fun _ => (hps k).isGenerator.mem_allowed) fun _ => (hpx k).isGenerator.mem_allowed
  have hm (k : κ) : (m k : ℤ) ≤ f k := (hp k).le_flow (hP.isRegular k) (hpg k) (Fin.last _)
  have hfB (k : κ) : f k ≤ B k := (hp k).flow_le (hpg k) (hB k) (Fin.last _)
  have hf (k : κ) : (W.toEnd k).flow (p k (Fin.last _)) (p k 1) = -f k := by
    have h1 := End.flow_add (e := W.toEnd k) ((hp k).isSmoothField (Fin.last _))
      ((hp k).isSmoothField 1) ((hp k).isSmoothField (Fin.last _))
    rw [End.flow_self ((hp k).isSmoothField _)] at h1
    exact eq_neg_of_add_eq_zero_left h1
  simp only [hf, finsum_eq_sum_of_fintype, Finset.sum_neg_distrib, ← sub_eq_add_neg] at hs
  have hf0 (k : κ) : 0 ≤ f k := (Nat.cast_nonneg _).trans (hm k)
  refine ⟨φ, hφ, (l₀, a), g, t₀, m, s, _, hl, hg, h, hs,
    sub_le_sub_left (Finset.sum_le_sum fun k _ => hfB k) d,
    sub_le_self _ (Finset.sum_nonneg fun k _ => hf0 k), fun h0 => ?_⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hf0 k).1 (sub_eq_self.1 h0)
  have h2 (k : κ) : m k = 0 := by
    have := hm k
    have := h1 k (Finset.mem_univ k)
    omega
  exact ⟨funext fun k => (hps k).eq ((show Fin.last (m k + 1) = 1 from
    Fin.ext (by simp [h2 k])) ▸ hpx k), h2⟩

/-- **Monopoles of one dimension** have a limit of at most the same dimension.  If it has the same
dimension, they converge to it after gauge transformations. -/
theorem Family.HasRegularEnds.exists_limit (hP : P.HasRegularEnds W C) {K : Set Λ}
    (hK : IsCompact K) {B : κ → ℕ} (hB : ∀ k, (N k).IsFlowBound (B k))
    {x : ∀ k, (N k).CriticalClass} {d : ℤ} {z : ℕ → Λ × (M → PairSpace)}
    (hz : ∀ n, z n ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d) ∧ (z n).1 ∈ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z' s d', Tendsto (fun n => (z (φ n)).1) atTop (𝓝 z'.1) ∧
      z' ∈ (P.problem C).solutions (W.ofDimension (P.problem C) s d') ∧ d - ∑ k, (B k : ℤ) ≤ d' ∧
      d' ≤ d ∧ (d' = d → s = x ∧ ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ n in atTop,
        ∃ v, IsGaugeEquivalent T (z (φ n)).2 v ∧ S.distance v z'.2 ≤ δ) := by
  obtain ⟨φ, hφ, z', g, t₀, m, s, d', hl, hg, h, hs, h1, h2, h3⟩ :=
    hP.exists_isBrokenLimit_le hK hB hz
  refine ⟨φ, hφ, z', s, d', hl, hs, h1, h2, fun h0 => ⟨(h3 h0).1, fun δ hδ => ?_⟩⟩
  have hgz (n : ℕ) : IsGaugeEquivalent T (z (φ n)).2 (gauge T (g n) (z (φ n)).2) :=
    ⟨g n, hg.contMDiff n, hg.norm_eq_one n, rfl⟩
  filter_upwards [h.eventually_exists_distance_le hP.isRegular (fun n =>
    isSmooth_gauge (hz (φ n)).1.1.isField.1 (hg.contMDiff n) (hg.norm_eq_one n))
      (fun n => (hgz n).mem_withLimits (hz (φ n)).1.2.1) (h3 h0).2 hδ] with n ⟨v, hv, hvδ⟩
  exact ⟨v, (equivalence_isGaugeEquivalent T).trans (hgz n) hv, hvδ⟩

/-- **Dimensions without monopoles** stay so near a parameter, if there are no monopoles of slightly
smaller dimensions either. -/
theorem Family.HasRegularEnds.eventually_notMem_solutions (hP : P.HasRegularEnds W C) {B : κ → ℕ}
    (hB : ∀ k, (N k).IsFlowBound (B k)) {l : Λ} {a b : ℤ}
    (h : ∀ x d, a - ∑ k, (B k : ℤ) ≤ d → d ≤ b → ∀ v,
      (l, v) ∉ (P.problem C).solutions (W.ofDimension (P.problem C) x d)) :
    ∀ᶠ l' in 𝓝 l, ∀ x d, a ≤ d → d ≤ b → ∀ v,
      (l', v) ∉ (P.problem C).solutions (W.ofDimension (P.problem C) x d) := by
  have h0 (k : κ) := (hP.isRegular k).finite_criticalClass
  suffices h1 : ∀ x, ∀ d ∈ Icc a b, ∀ᶠ l' in 𝓝 l, ∀ v,
      (l', v) ∉ (P.problem C).solutions (W.ofDimension (P.problem C) x d) by
    filter_upwards [eventually_all.2 fun x => (eventually_all_finite (finite_Icc a b)).2 (h1 x)]
      with l' hl x d ha hb using hl x d ⟨ha, hb⟩
  intro x d hd
  by_contra h1
  obtain ⟨l', hl, h1⟩ := exists_seq_forall_of_frequently (not_eventually.1 h1)
  push Not at h1
  choose v hv using h1
  obtain ⟨φ, hφ, z', s, d', h2, h3, h4, h5, -⟩ := hP.exists_limit hl.isCompact_insert_range hB
    (z := fun n => (l' n, v n)) fun n => ⟨hv n, .inr ⟨n, rfl⟩⟩
  obtain rfl : z'.1 = l := tendsto_nhds_unique h2 (hl.comp hφ.tendsto_atTop)
  exact h s d' ((sub_le_sub_right hd.1 _).trans h4) (h5.trans hd.2) z'.2 h3

variable {Λ' Ψ' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
  [NormedAddCommGroup Ψ'] [NormedSpace ℝ Ψ'] [FiniteDimensional ℝ Ψ'] {P' : S.Family Λ'}
  {C' : Λ' → (M → PairSpace) → Ψ'} {l : Λ} {v : M → PairSpace} {x : ∀ k, (N k).CriticalClass}
  {d : ℤ}

/-- **The dimension in other families.**  At a monopole it depends only on the numbers of parameters
and conditions. -/
theorem Family.IsCylindrical.hasDimension (hP : P.IsCylindrical W) (hP' : P'.IsCylindrical W)
    (hN : ∀ k, (N k).IsRegular) (hC : S.theory.IsCondition C) (hC' : S.theory.IsCondition C')
    (hv : (P.problem C).IsSolution (l, v)) (hx : v ∈ withLimits W.toEnd x)
    (hd : (P.problem C).HasDimension (l, v) (d + finrank ℝ Λ - finrank ℝ Ψ)) (l' : Λ') :
    (P'.problem C').HasDimension (l', v) (d + finrank ℝ Λ' - finrank ℝ Ψ') := by
  obtain ⟨w, hwf, hw, y, hy, h⟩ := W.exists_isAsymptotic_of_mem_withLimits hN hP.hasEnds hv hx
  have hyn (k : κ) := (hN k).isNondegenerate (hy k).isMonopole
  refine (P'.isGaugeInvariant_problem hC').hasDimension hwf hv.isField
    ((equivalence_isGaugeEquivalent T).symm hw) ?_
  exact hasDimension_of_isAsymptotic W.isEndSystem (fun k => (hyn k).1) (fun k => (hyn k).2)
    hP.hasEnds.isAdapted (hP.posDef l) hP'.hasEnds.isAdapted (hP'.posDef l') h.1 h.2 hC' h.1 h.2
      ((P.isGaugeInvariant_problem hC).hasDimension hv.isField hwf hw hd)

/-- The same for families with regular ends. -/
theorem Family.HasRegularSlices.hasDimension (hP : P.HasRegularSlices W C)
    (hP' : P'.HasRegularSlices W C') (hv : (P.problem C).IsSolution (l, v))
    (hx : v ∈ withLimits W.toEnd x)
    (hd : (P.problem C).HasDimension (l, v) (d + finrank ℝ Λ - finrank ℝ Ψ)) (l' : Λ') :
    (P'.problem C').HasDimension (l', v) (d + finrank ℝ Λ' - finrank ℝ Ψ') :=
  hP.toIsCylindrical.hasDimension hP'.toIsCylindrical hP.isRegular hP.isCondition hP'.isCondition
    hv hx hd l'

end FurtherProofs.MonopoleKnot.SpincBundle
