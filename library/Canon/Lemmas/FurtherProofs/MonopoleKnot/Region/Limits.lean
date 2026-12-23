/-
Limits of monopoles and the trajectories which they lose.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.SmallerDimension
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.TwistedPairs

/-!
# Limits of monopoles in a region

Monopoles of one dimension on a four-manifold with ends have a limit after gauge transformations.
Trajectories which are lost at an end lead from the class to which the monopoles tend there to the
class to which their limit tends, or back, and the dimension of the limit is smaller by their flow.
Conditions on the monopoles converge to their values at the limit.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsLower`: trajectories between classes with degrees.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.End.IsBrokenLimit.reflTransGen`: the lost trajectories.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsBrokenLimit.tendsto_condition`: the conditions.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularEnds.exists_limit_of_reaches`: the
  limit.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory MonopoleFloer Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A trajectory leads from the class `p.1` to the class `q.1`, and the degree falls from `p.2` to
`q.2`. -/
def SliceDatum.IsLower (D : SliceDatum) (p q : D.CriticalClass × ℤ) : Prop :=
  ∃ x y w, p.1.IsRepresentedBy x ∧ q.1.IsRepresentedBy y ∧
    IsFlowLine D.isLocalFrameOn D.field D.perturbation x y w ∧ D.flow x y = p.2 - q.2

namespace SpincBundle

open InstantonKnot

section End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : InstantonKnot.MetricFrame I M 4} {S : SpincBundle T}
  {e : S.End} {t₀ : ℝ} {u : ℕ → M → PairSpace} {z : ℕ → ℝ → MonopoleFloer.Field e.datum.Slice}
  {m : ℕ} {τ : Fin (m + 1) → ℕ → ℝ} {w : Fin (m + 1) → ℝ → MonopoleFloer.Field e.datum.Slice}
  {x : Fin (m + 2) → MonopoleFloer.Field e.datum.Slice}
  (h : e.IsBrokenLimit t₀ (fun _ => ⊤) u z τ w x)
include h

/-- **The lost pieces are trajectories** between the classes of their limits. -/
theorem End.IsBrokenLimit.isLower {i : Fin (m + 1)} (hi : i ≠ 0) {a b : e.datum.CriticalClass}
    (ha : a.IsRepresentedBy (x i.castSucc)) (hb : b.IsRepresentedBy (x i.succ)) (k : ℤ) :
    (e.sign = 1 → e.datum.IsLower (a, e.flow (x i.castSucc) (x i.succ) + k) (b, k)) ∧
      (e.sign = -1 → e.datum.IsLower (b, e.flow (x i.castSucc) (x i.succ) + k) (a, k)) :=
  ⟨fun hσ => ⟨_, _, _, ha, hb, (h.isFlowLine hi).1 (by norm_num [hσ]), by
    rw [End.flow, if_pos (hσ ▸ one_pos), add_sub_cancel_right]⟩, fun hσ => ⟨_, _, _, hb, ha,
      (h.isFlowLine hi).2 (by norm_num [hσ]), by
        rw [End.flow, if_neg (by norm_num [hσ]), add_sub_cancel_right]⟩⟩

/-- **Chains of lost trajectories** join the limit of the first piece to that of the last one.  The
degree falls by their flow. -/
theorem End.IsBrokenLimit.reflTransGen (he : e.datum.IsRegular) {a b : e.datum.CriticalClass}
    (ha : a.IsRepresentedBy (x 1)) (hb : b.IsRepresentedBy (x (Fin.last _))) (k : ℤ) :
    (e.sign = 1 → Relation.ReflTransGen e.datum.IsLower
      (a, e.flow (x 1) (x (Fin.last _)) + k) (b, k)) ∧
    (e.sign = -1 → Relation.ReflTransGen e.datum.IsLower
      (b, e.flow (x 1) (x (Fin.last _)) + k) (a, k)) := by
  have hx := h.isGenerator he (fun _ => ha.isGenerator.mem_allowed) fun _ =>
    hb.isGenerator.mem_allowed
  rw [← Fin.succ_last] at hb ⊢
  generalize Fin.last m = i at hb ⊢
  induction i using Fin.induction generalizing b k with
  | zero =>
    obtain rfl := ha.eq hb
    rw [Fin.succ_zero_eq_one, End.flow_self (h.isSmoothField _), zero_add]
    exact ⟨fun _ => .refl, fun _ => .refl⟩
  | succ i hi =>
    obtain ⟨c, hc⟩ := (hx i.castSucc).exists_isRepresentedBy
    have h1 := h.isLower i.succ_ne_zero (Fin.succ_castSucc i ▸ hc) hb
    have h2 := End.flow_add (e := e) (h.isSmoothField 1) (h.isSmoothField i.castSucc.succ)
      (h.isSmoothField i.succ.succ)
    rw [← Fin.succ_castSucc] at h1
    refine ⟨fun hσ => ?_, fun hσ => ?_⟩
    · have h3 := ((hi _ hc).1 hσ).tail ((h1 k).1 hσ)
      rwa [← add_assoc, h2] at h3
    · have h3 := ((hi k hc).2 hσ).head ((h1 _).2 hσ)
      rwa [← add_assoc, add_comm (e.flow _ _) (e.flow _ _), h2] at h3

end End

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : S.Family Λ}
  {C : Λ → (M → PairSpace) → Φ}

/-- **Conditions converge** at a broken limit of bounded pairs with given limits. -/
theorem Ends.IsBrokenLimit.tendsto_condition [Finite κ] (hN : ∀ k, (N k).IsRegular)
    {z : ℕ → Λ × (M → PairSpace)} (hz : ∀ n, S.theory.IsField (z n).2)
    {b : ∀ k, (N k).CriticalClass} (hb : ∀ n, (z n).2 ∈ withLimits W.toEnd b) {l₀ : Λ}
    (hl : Tendsto (fun n => (z n).1) atTop (𝓝 l₀)) {g : ℕ → M → ℂ} {a : M → PairSpace}
    (hg : S.TendstoGauge (fun n => (z n).2) g a) {t₀ : ℝ} {m : κ → ℕ}
    (h : W.IsBrokenLimit t₀ (fun n => gauge T (g n) (z n).2) a m)
    (hC : S.theory.IsCondition C) :
    Tendsto (fun n => C (z n).1 (z n).2) atTop (𝓝 (C l₀ a)) := by
  have hus (n : ℕ) : S.pairs.IsSmooth (gauge T (g n) (z n).2) :=
    isSmooth_gauge (hz n).1 (hg.contMDiff n) (hg.norm_eq_one n)
  choose y τ w p hk using h.isBrokenLimit
  have hpx (k : κ) : (b k).IsRepresentedBy (p k (Fin.last _)) :=
    (hk k).isRepresentedBy (hN k) hus fun n =>
      IsGaugeEquivalent.mem_withLimits ⟨g n, hg.contMDiff n, hg.norm_eq_one n, rfl⟩ (hb n)
  have hua (q : M) : Tendsto (fun n => gauge T (g n) (z n).2 q) atTop (𝓝 (a q)) :=
    ((MetricBundle.convergesSmoothly_iff isOpen_univ (fun n x _ => (hus n).isSmoothAt x)
      fun x _ => h.isSmooth.isSmoothAt x).1 h.convergesSmoothly q trivial).tendsto_apply
  have haF : S.theory.IsField a := ⟨h.isSmooth, exists_norm_le_of_isAsymptotic W.isEndSystem
    h.isSmooth (fun k => (hk k).isSmoothField 1) fun k =>
      ⟨t₀, (hk k).exists_isAsymptotic hua (hN k)⟩⟩
  obtain ⟨v, hv, hva, hvp, -⟩ := exists_common_limits W.isEndSystem hN h.pos hus h.isSmooth
    h.convergesSmoothly hk fun k => (hpx k).isMonopole.spinor_ne_zero
  obtain ⟨K, hK, hKC⟩ := hC.exists_isCompact
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨η', hη', h1⟩ := hKC l₀ a haF η hη
  filter_upwards [hvp, (tendsto_iff_norm_sub_tendsto_zero.1 hl).eventually_lt_const hη',
    hva 0 K (subset_univ _) hK _ (ENNReal.ofReal_pos.2 (half_pos hη'))] with n h2 h3 h4
  have h5 : S.theory.IsField (v n) := ⟨(hv n).1, exists_norm_le_of_isAsymptotic W.isEndSystem
    (hv n).1 (fun k => (hpx k).isMonopole.smooth) fun k => ⟨_, h2 k⟩⟩
  rw [hC.eq_of_isGaugeEquivalent (z n).1 (hz n) ((equivalence_isGaugeEquivalent T).trans
    ⟨g n, hg.contMDiff n, hg.norm_eq_one n, rfl⟩ (hv n).2), dist_eq_norm]
  refine h1 (z n).1 (v n) h5 h3 fun x hx => ?_
  have h6 := h4 x hx
  rw [MetricBundle.orderSize_zero, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (half_pos hη').le] at h6
  exact h6.trans_lt (half_lt_self hη')

/-- **Monopoles of one dimension** have a limit of at most the same dimension.  Lost trajectories
join its limits at the ends to those of the monopoles, and conditions converge.  The flow of the
trajectories which are lost at the end `k` is `f k`. -/
theorem Family.HasRegularEnds.exists_limit_of_reaches [T2Space M] [SigmaCompactSpace M]
    [Fintype κ] [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] {x : ∀ k, (N k).CriticalClass}
    (hP : P.HasRegularEnds W C) {K : Set Λ} (hK : IsCompact K) {B : κ → ℕ}
    (hB : ∀ k, (N k).IsFlowBound (B k)) {d : ℤ} {z : ℕ → Λ × (M → PairSpace)}
    (hz : ∀ n, z n ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d) ∧ (z n).1 ∈ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z' s d', Tendsto (fun n => (z (φ n)).1) atTop (𝓝 z'.1) ∧
      z' ∈ (P.problem C).solutions (W.ofDimension (P.problem C) s d') ∧ d - ∑ k, (B k : ℤ) ≤ d' ∧
      d' ≤ d ∧ (d' = d → s = x ∧ ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ n in atTop,
        ∃ v, IsGaugeEquivalent T (z (φ n)).2 v ∧ S.distance v z'.2 ≤ δ) ∧
      (∃ f : κ → ℤ, d = d' + ∑ k, f k ∧ ∀ k j,
        (ε k = -1 → Relation.ReflTransGen (N k).IsLower (x k, f k + j) (s k, j)) ∧
        (ε k = 1 → Relation.ReflTransGen (N k).IsLower (s k, f k + j) (x k, j))) ∧
      ∀ {b : Λ → (M → PairSpace) → ℝ}, S.theory.IsCondition b →
        Tendsto (fun n => b (z (φ n)).1 (z (φ n)).2) atTop (𝓝 (b z'.1 z'.2)) := by
  obtain ⟨φ, hφ, z', g, t₀, m, s, d', hl, hg, h, hs, h1, h2, h3⟩ :=
    hP.exists_isBrokenLimit_le hK hB hz
  refine ⟨φ, hφ, z', s, d', hl, hs, h1, h2, fun h0 => ⟨(h3 h0).1, fun δ hδ => ?_⟩, ?_,
    h.tendsto_condition hP.isRegular (fun n => (hz (φ n)).1.1.isField)
      (fun n => (hz (φ n)).1.2.1) hl hg⟩
  · filter_upwards [h.eventually_exists_distance_le hP.isRegular (fun n =>
      isSmooth_gauge (hz (φ n)).1.1.isField.1 (hg.contMDiff n) (hg.norm_eq_one n)) (fun n =>
        IsGaugeEquivalent.mem_withLimits ⟨g n, hg.contMDiff n, hg.norm_eq_one n, rfl⟩
          (hz (φ n)).1.2.1) (h3 h0).2 hδ] with n ⟨v, hv, hvδ⟩
    exact ⟨v, (equivalence_isGaugeEquivalent T).trans
      ⟨g n, hg.contMDiff n, hg.norm_eq_one n, rfl⟩ hv, hvδ⟩
  · obtain ⟨s', p, hs', hp⟩ := h.exists_classes hP (fun n => (hz (φ n)).1) hl hg
    obtain rfl := hP.eq_of_mem_withLimits hs.1 hs.2.1 hs'.2.1
    obtain ⟨L, hL, -, h4⟩ := hs.2.2
    obtain ⟨L', hL', -, h5⟩ := hs'.2.2
    obtain rfl := hL.eq hL'
    have h6 (k : κ) : (W.toEnd k).flow (p k (Fin.last _)) (p k 1) +
        (W.toEnd k).flow (p k 1) (p k (Fin.last _)) = 0 := by
      obtain ⟨⟨y, τ, w, hk⟩, -⟩ := hp k
      rw [End.flow_add (hk.isSmoothField _) (hk.isSmoothField _) (hk.isSmoothField _),
        End.flow_self (hk.isSmoothField _)]
    refine ⟨fun k => (W.toEnd k).flow (p k 1) (p k (Fin.last _)), ?_, fun k j => ?_⟩
    · rw [← h4, h5, finsum_eq_sum_of_fintype, add_assoc, ← Finset.sum_add_distrib,
        Finset.sum_eq_zero fun k _ => h6 k, add_zero]
    · obtain ⟨⟨y, τ, w, hk⟩, ha, hb⟩ := hp k
      exact (hk.reflTransGen (hP.isRegular k) ha hb j).symm

end SpincBundle

end FurtherProofs.MonopoleKnot
