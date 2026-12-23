/-
The functional decreases by a definite amount along each trajectory which monopoles lose.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.SmallerDimension

/-!
# Limits of monopoles with a bound for the functional

There is a positive number such that the functional decreases at least by it along each trajectory
that moves.  So monopoles of one dimension converge after gauge transformations, if the sum of the
functionals of their limits at the ends is so near to its largest value for monopoles that no
trajectory can be lost.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsFunctionalGap D η`: the functional decreases by `η`.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_isFunctionalGap`: there is such an `η`.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularSlices.exists_limit_of_functional`: the
  limit.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory MonopoleFloer Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

namespace SliceDatum

/-- The functional decreases at least by `η` along each flow line that moves. -/
def IsFunctionalGap (D : SliceDatum) (η : ℝ) : Prop :=
  ∀ ⦃x y z⦄, IsSmoothField x → IsSmoothField y →
    IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z → (∃ t, z t ≠ z 0) →
      η ≤ D.functional x - D.functional y

/-- **The functional decreases by a definite amount** along flow lines that move. -/
theorem IsRegular.exists_isFunctionalGap {D : SliceDatum} (hD : D.IsRegular) :
    ∃ η > 0, D.IsFunctionalGap η := by
  obtain ⟨η, hη, h⟩ := hD.isMorse.exists_lt_localEnergy D.contMDiff_field D.field_ne_zero D.isTame
  refine ⟨η / 4, by positivity, fun x y z hx hy hz hne => ?_⟩
  obtain ⟨t, ht⟩ := h x y z hz (fun _ => mem_univ _) hne
  have hs := isSmoothField_slice hz.smooth
  have hlim {l : Filter ℝ} {p : MonopoleFloer.Field D.Slice} (hp : IsSmoothField p)
      (h : TendsToField D.frame l z p) :
      Tendsto (fun t => D.functional (z t)) l (𝓝 (D.functional p)) :=
    D.tendsto_functional hs hp ((tendsToField_iff D.isLocalFrameOn hs hp).1 h)
  have hanti : Antitone fun t => D.functional (z t) := fun a b hab =>
    functional_le_of_isFlowOn hab ⟨hz.smooth, fun s _ => hz.flow s⟩
  have h1 := integral_fieldNorm_sq_le (D := D) (show t - 2 ≤ t + 3 by linarith)
    ⟨hz.smooth, fun s _ => hz.flow s⟩
  have h2 := hanti.ge_of_tendsto (hlim hx hz.tendsto_atBot) (t - 2)
  have h3 := hanti.le_of_tendsto (hlim hy hz.tendsto_atTop) (t + 3)
  have h4 := ht.trans_le h1
  linarith

end SliceDatum

namespace SpincBundle

open InstantonKnot

/-- **The functional decreases** if a trajectory is lost at an end. -/
theorem End.IsBrokenLimit.functional_le_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
    {S : SpincBundle T} {e : S.End} {t₀ : ℝ} {u : ℕ → M → PairSpace}
    {z : ℕ → ℝ → MonopoleFloer.Field e.datum.Slice} {m : ℕ} {τ : Fin (m + 1) → ℕ → ℝ}
    {w : Fin (m + 1) → ℝ → MonopoleFloer.Field e.datum.Slice}
    {x : Fin (m + 2) → MonopoleFloer.Field e.datum.Slice}
    (h : e.IsBrokenLimit t₀ (fun _ => ⊤) u z τ w x) {η : ℝ} (hη : e.datum.IsFunctionalGap η)
    (hm : m ≠ 0) :
    e.sign * (e.datum.functional (x (Fin.last _)) - e.datum.functional (x 1)) ≤ -η := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have h0 : Fin.last (m + 1) ≠ 0 := Fin.last_pos.ne'
  have h1 (t : ℝ) := (h.isFlowOn_piece (Fin.last (m + 1))).2 t fun h => (h0 h).elim
  have h2 := h.tendsToField_atBot h0
  have h3 := h.functional_le (Fin.last m).castSucc
  rw [Fin.succ_castSucc, Fin.succ_last] at h3
  obtain ⟨s, hs⟩ := ((h.moves _ h0).resolve_left fun h0 => EReal.coe_ne_top _ (h0 0)).2
  rcases mul_self_eq_one_iff.1 e.sign_mul_self with hσ | hσ
  · simp only [hσ, one_mul] at h1 h3 ⊢
    have h4 := hη (h.isSmoothField _) (h.isSmoothField _)
      ⟨h.isSmoothFamily _, h1, h2, h.tendsToField_atTop _⟩ ⟨s, hs⟩
    rw [Fin.succ_last] at h4
    linarith
  · simp only [hσ, neg_one_mul] at h1 h3 ⊢
    have h4 := hη (z := fun t => w (Fin.last (m + 1)) (-t)) (h.isSmoothField _) (h.isSmoothField _)
      ⟨isSmoothFamily_comp (h.isSmoothFamily _) contDiff_neg, h1,
        (h.tendsToField_atTop _).comp tendsto_neg_atBot_atTop, h2.comp tendsto_neg_atTop_atBot⟩
      ⟨-s, by simpa using hs⟩
    rw [Fin.succ_last] at h4
    linarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}
  {Λ Ψ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ]
  [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Ψ] {P : S.Family Λ} {C : Λ → (M → PairSpace) → Ψ}

/-- **Monopoles with a large functional at the ends** converge after gauge transformations. -/
theorem Family.HasRegularSlices.exists_limit_of_functional (hP : P.HasRegularSlices W C) {K : Set Λ}
    (hK : IsCompact K) {η δ : ℝ} (hη : ∀ k, (N k).IsFunctionalGap η)
    (hδ : ∀ z, (P.problem C).IsSolution z → z.1 ∈ K → ∀ y, (∀ k, IsSmoothField (y k)) →
      IsAsymptotic W.toEnd z.2 y → ∑ k, ε k * (N k).functional (y k) ≤ δ)
    {x : ∀ k, (N k).CriticalClass} {d : ℤ}
    (hx : ∀ z ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d), z.1 ∈ K → ∀ y,
      (∀ k, (N k).IsGenerator (y k)) → IsAsymptotic W.toEnd z.2 y →
        δ - η < ∑ k, ε k * (N k).functional (y k))
    {z : ℕ → Λ × (M → PairSpace)}
    (hz : ∀ n, z n ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d) ∧ (z n).1 ∈ K) :
    ∃ z' ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => (z (φ n)).1) atTop (𝓝 z'.1) ∧ ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ n in atTop,
        ∃ v, IsGaugeEquivalent T (z (φ n)).2 v ∧ S.distance v z'.2 ≤ δ := by
  obtain ⟨φ, l₀, g, a, t₀, m, hφ, hl, hg, h⟩ := hP.exists_isBrokenLimit hK hz
  obtain ⟨p, ⟨hs, ha⟩, hp, hd, hn⟩ := h.exists_limits (fun n => (hz (φ n)).1) hl hg hP
  obtain ⟨n, v, hv, hv'⟩ := hn.exists
  choose hb hpx using hp
  choose y τ w hb using hb
  have hl₀ : l₀ ∈ K := hK.isClosed.mem_of_tendsto hl (.of_forall fun n => (hz (φ n)).2)
  have h1 := hδ (l₀, a) hs hl₀ (fun k => p k 1) (fun k => (hb k).isSmoothField 1) ha
  have h2 := hx _ hv' (hz (φ n)).2 (fun k => p k (Fin.last _)) (fun k => (hpx k).isGenerator) hv
  -- nothing is lost
  have hm (k : κ) : m k = 0 := by
    by_contra hk
    have h3 (j : κ) : 0 ≤ ε j * (N j).functional (p j 1) -
        ε j * (N j).functional (p j (Fin.last _)) := by
      have h4 : ε j * ((N j).functional (p j (Fin.last _)) - (N j).functional (p j 1)) ≤ 0 :=
        (hb j).functional_le (Fin.last _)
      linarith
    have h4 : ε k * ((N k).functional (p k (Fin.last _)) - (N k).functional (p k 1)) ≤ -η :=
      (hb k).functional_le_neg (hη k) hk
    have h5 := Finset.single_le_sum (fun j _ => h3 j) (Finset.mem_univ k)
    rw [Finset.sum_sub_distrib] at h5
    linarith
  have hp1 (k : κ) : p k (Fin.last _) = p k 1 := congrArg (p k) (Fin.ext (by simp [hm k]))
  have h0 : d + ∑ᶠ k, (W.toEnd k).flow (p k (Fin.last _)) (p k 1) = d := by
    simp [hp1, End.flow_self ((hb _).isSmoothField 1)]
  refine ⟨_, h0 ▸ hd x fun k => hp1 k ▸ hpx k, φ, hφ, hl, fun δ hδ => ?_⟩
  have hgz (n : ℕ) : IsGaugeEquivalent T (z (φ n)).2 (gauge T (g n) (z (φ n)).2) :=
    ⟨g n, hg.contMDiff n, hg.norm_eq_one n, rfl⟩
  filter_upwards [h.eventually_exists_distance_le hP.isRegular (fun n =>
    isSmooth_gauge (hz (φ n)).1.1.isField.1 (hg.contMDiff n) (hg.norm_eq_one n))
      (fun n => (hgz n).mem_withLimits (hz (φ n)).1.2.1) hm hδ] with n ⟨v, hv, hvδ⟩
  exact ⟨v, (equivalence_isGaugeEquivalent T).trans (hgz n) hv, hvδ⟩

end SpincBundle

end FurtherProofs.MonopoleKnot
