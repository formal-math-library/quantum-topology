/-
Sequences of monopoles are near critical classes between the times at which they lose trajectories.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.NoLoss
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.BrokenLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceFunction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.NeckTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.DistanceBounds

/-!
# Broken limits and critical classes

A sequence of monopoles tends to a broken limit.  Between the times at which an end loses
trajectories, and after the last of them, the monopoles are near critical classes.  If nothing is
lost, then the monopoles converge in `L²_2` and in the distance of pairs.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.End.IsBrokenLimit.exists_isNear`: the classes.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsBrokenLimit.isBounded`: the limit.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsBrokenLimit.exists_isSecondJet_le`: the
  convergence in `L²_2`.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsBrokenLimit.eventually_exists_distance_le`: the
  convergence in the distance of pairs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

section End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {e : S.End}
  {t₀ : ℝ} {u : ℕ → M → PairSpace} {z : ℕ → ℝ → MonopoleFloer.Field e.datum.Slice} {m : ℕ}
  {τ : Fin (m + 1) → ℕ → ℝ} {w : Fin (m + 1) → ℝ → MonopoleFloer.Field e.datum.Slice}
  {x : Fin (m + 2) → MonopoleFloer.Field e.datum.Slice}

/-- **Between the pieces**, and after the last one, the pairs are near classes. -/
theorem End.IsBrokenLimit.exists_isNear (h : e.IsBrokenLimit t₀ (fun _ => ⊤) u z τ w x)
    (ht₀ : 0 < t₀) {δ : ℝ} (hδ : 0 < δ) : ∃ R, ∀ᶠ n in atTop, ∀ v, S.pairs.IsSmooth v →
      IsGaugeEquivalent T v (u n) → ∀ (i : Fin (m + 1)) (s : e.datum.CriticalClass),
        s.IsRepresentedBy (x i.succ) → ∀ t, τ i n + R ≤ e.sign * t →
          (∀ j, i < j → e.sign * t ≤ τ j n - R) → e.datum.IsNear δ (e.slice v t) s := by
  obtain ⟨R, hR⟩ := h.tendsto_between 0 δ hδ
  refine ⟨|R|, ?_⟩
  filter_upwards [hR, eventually_add_le h.tendsto_sub 0] with n hn hτ v hv hvu i s hs t ht ht'
  obtain ⟨g, hg, hg1, hgv⟩ := hvu
  have h1 : t₀ ≤ e.sign * t :=
    (h.mem i n).1.trans ((le_add_of_nonneg_right (abs_nonneg R)).trans ht)
  have h2 : t ∈ e.times := (e.mem_times t).2 (ht₀.trans_le h1)
  have h3 : e.sign * (e.sign * t) = t := by rw [← mul_assoc, e.sign_mul_self, one_mul]
  have h4 := h.slice_eq n _ h1 le_top
  rw [h3, ← hgv] at h4
  refine ⟨_, hs, _, e.toNeck.mem_gaugeGroup hg hg1 h2, ?_⟩
  rw [← e.toNeck.slice_gauge hg h2]
  refine (congrArg (fun y => fieldNorm e.datum.frame 0 (y - x i.succ)) h4).trans_le
    (hn i.succ _ ⟨h1, le_top⟩ (fun j hj => ?_) fun j hj => ?_)
  · rcases (Fin.castSucc_lt_succ_iff.1 hj).eq_or_lt with rfl | hj
    · linarith [le_abs_self R]
    · linarith [hτ j i hj, le_abs_self R]
  · linarith [ht' j (Fin.succ_le_castSucc_iff.1 hj), le_abs_self R]

end End

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] in
/-- **The limit** is bounded with its derivative. -/
theorem Ends.IsBrokenLimit.isBounded (hN : ∀ k, (N k).IsRegular) {t₀ : ℝ} {u : ℕ → M → PairSpace}
    {a : M → PairSpace} {m : κ → ℕ} (h : W.IsBrokenLimit t₀ u a m)
    (hu : ∀ n, S.pairs.IsSmooth (u n)) : S.pairs.IsBounded a := by
  choose z τ w x hx using h.isBrokenLimit
  have hua (q : M) : Tendsto (fun n => u n q) atTop (𝓝 (a q)) :=
    ((MetricBundle.convergesSmoothly_iff isOpen_univ (fun n x _ => (hu n).isSmoothAt x)
      fun x _ => h.isSmooth.isSmoothAt x).1 h.convergesSmoothly q trivial).tendsto_apply
  obtain ⟨A, hA⟩ := exists_orderSize_le_of_isAsymptotic W.isEndSystem h.isSmooth
    (fun k => (hx k).isSmoothField 1) (fun k => ⟨t₀, (hx k).exists_isAsymptotic hua (hN k)⟩) 1
  refine ⟨h.isSmooth, A, fun y => ?_⟩
  simp only [← ENNReal.ofReal_le_ofReal_iff A.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm]
  exact ⟨le_self_add.trans (hA y), le_add_self.trans (hA y)⟩

/-- **Sequences which lose nothing** converge in `L²_2`, after gauge transformations. -/
theorem Ends.IsBrokenLimit.exists_isSecondJet_le (hN : ∀ k, (N k).IsRegular) {t₀ : ℝ}
    {u : ℕ → M → PairSpace} {a : M → PairSpace} {m : κ → ℕ} (h : W.IsBrokenLimit t₀ u a m)
    (hu : ∀ n, S.pairs.IsSmooth (u n)) {b : ∀ k, (N k).CriticalClass}
    (hb : ∀ n, u n ∈ withLimits W.toEnd b) (hm : ∀ k, m k = 0) :
    ∃ v : ℕ → M → PairSpace, (∀ n, S.pairs.IsSmooth (v n) ∧ IsGaugeEquivalent T (u n) (v n)) ∧
      ∀ δ > 0, ∀ᶠ n in atTop, ∃ J : S.pairs.secondJets,
        S.pairs.IsSecondJet J.1 (fun p => v n p - a p) ∧ ‖J‖ ≤ δ := by
  obtain rfl : m = fun _ => 0 := funext hm
  choose z τ w x hx using h.isBrokenLimit
  exact SpincBundle.exists_isSecondJet_le W.isEndSystem hN h.pos hu h.isSmooth h.convergesSmoothly
    hx fun k => ((hx k).isRepresentedBy (hN k) hu hb).isMonopole.spinor_ne_zero

/-- **Sequences which lose nothing** converge in the distance of pairs, after gauge
transformations. -/
theorem Ends.IsBrokenLimit.eventually_exists_distance_le (hN : ∀ k, (N k).IsRegular) {t₀ : ℝ}
    {u : ℕ → M → PairSpace} {a : M → PairSpace} {m : κ → ℕ} (h : W.IsBrokenLimit t₀ u a m)
    (hu : ∀ n, S.pairs.IsSmooth (u n)) {b : ∀ k, (N k).CriticalClass}
    (hb : ∀ n, u n ∈ withLimits W.toEnd b) (hm : ∀ k, m k = 0) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ v, IsGaugeEquivalent T (u n) v ∧ S.distance v a ≤ δ := by
  obtain ⟨v, hv, hva⟩ := h.exists_isSecondJet_le hN hu hb hm
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨K, hK⟩ := exists_distance_le (h.isBounded hN hu) hC
  obtain ⟨η, hη, hη1, hηδ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ K * ENNReal.ofReal η ≤ δ := by
    have h2 : Tendsto (fun ε : ℝ => K * ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
      have h3 := (ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using ENNReal.Tendsto.const_mul (a := (K : ℝ≥0∞)) h3 (.inr ENNReal.coe_ne_top)
    exact ((h2.eventually (ge_mem_nhds hδ)).and (Ioc_mem_nhdsGT one_pos)).exists.imp
      fun _ h => ⟨h.2.1, h.2.2, h.1⟩
  filter_upwards [hva η hη] with n ⟨J, hJ, hJη⟩
  refine ⟨v n, (hv n).2, ?_⟩
  have h1 := hK (fun p => v n p - a p) 0 J 0 hJ .zero (hJη.trans hη1) (by simp)
  have h2 : a + (fun p => v n p - a p) = v n := add_sub_cancel a (v n)
  rw [h2, add_zero, sub_zero] at h1
  refine h1.trans ((mul_le_mul_right ?_ _).trans hηδ)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hJη

end FurtherProofs.MonopoleKnot.SpincBundle
