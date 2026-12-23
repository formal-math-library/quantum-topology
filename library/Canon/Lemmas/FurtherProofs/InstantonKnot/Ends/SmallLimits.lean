/-
Solutions on a four-manifold with ends whose limits have small dimension.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.SegmentTimes
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LimitsBefore
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularDimensions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LocalEquivalence

/-!
# Limits of small dimension

Solutions of small dimension on a four-manifold with ends converge on the compact sets, and also
near times which tend to infinity on an end.  The dimensions of what is lost elsewhere are not
negative, and each bubble counts eight.  So there are no bubbles, and the dimensions of the limits
are not larger.  If the equation is regular up to this dimension, then so are the limits.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasEndLimit W l A k t d`: near the times
  `t i` on the end `k` the connections `A i` converge to a trajectory of dimension at most `d`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasSmallLimits W P l Z b A d`: all limits of
  the connections `A i` up to the times `b i` of the ends in `Z` have dimension at most `d`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsLimitBefore.eventually_norm_sub_le`: limits
  without bubbles on the compact sets.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsSegmentBetween.hasEndLimit`: limits on the
  ends.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.hasLimitsBefore`: sets of
  connections whose sequences have limits of small dimension.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A property which holds in the end holds everywhere after a change of the indices. -/
theorem exists_eventually_eq_self {ι : Type*} {l : Filter ι} [l.NeBot] {p : ι → Prop}
    (h : ∀ᶠ i in l, p i) : ∃ ψ : ι → ι, Tendsto ψ l l ∧ (∀ i, p (ψ i)) ∧ ∀ᶠ i in l, ψ i = i := by
  classical
  obtain ⟨j, hj⟩ := h.exists
  have h1 : ∀ᶠ i in l, (if p i then i else j) = i := h.mono fun i hi => if_pos hi
  refine ⟨_, tendsto_id.congr' (h1.mono fun i hi => hi.symm), fun i => ?_, h1⟩
  split_ifs with hi
  exacts [hi, hj]

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {ι : Type*} {d : ℤ}

/-- **Trajectories on a segment of small dimension.** -/
private theorem SliceDatum.IsSegment.exists_trajectory_le {N : SliceDatum J}
    {D : ι → ℝ × N.Slice → FormSpace} {s s' : N.CriticalClass} {a b τ : ι → ℝ} [J.Boundaryless]
    [ConnectedSpace N.Slice] {l : Ultrafilter ι} (hN : N.term.IsRegular)
    {c : N.CriticalClass → N.CriticalClass → ℝ} (hc : N.IsGrading c) (h : N.IsSegment l D a b s s')
    (ha : Tendsto (fun n => τ n - a n) l atTop) (hb : Tendsto (fun n => b n - τ n) l atTop) {q : ℝ}
    (hq : Tendsto (fun n => N.bundle.intervalCharge (D n) (a n) (b n)) l (𝓝 q))
    (hqd : 8 * q + c s s' ≤ d) (hd : d ≤ 7) :
    ∃ (T : ι → ℝ) (s₁ s₂ : N.CriticalClass) (B : ℝ × N.Slice → FormSpace), Tendsto T l atTop ∧
      N.IsTrajectoryLimit l (fun n => D n ∘ translate N.Slice (τ n)) T s₁ s₂ B 0 ∧
        8 * N.bundle.cylinder.charge B + c s₁ s₂ ≤ d := by
  obtain ⟨T, s₁, s₂, B, m, q₁, q₂, hT, hB, hq₁, hq₂, h1⟩ := h.exists_trajectory hN ha hb
    ⟨2 * Real.pi ^ 2 * (q + 1) + 2 * N.term.bound, by
      filter_upwards [hq.eventually_le_const (lt_add_one q), h.isSolutionOn 1, h.le] with n h1 h2 h3
      refine (N.term.integral_sum_sq_le (h.isConnection n) h3 fun t ht y i =>
        h2.selfDualCurvature_add t ⟨by linarith [ht.1], by linarith [ht.2]⟩ y i).trans ?_
      rw [QuaternionBundle.intervalCharge, inv_mul_le_iff₀ (by positivity)] at h1
      linarith⟩
  obtain ⟨e₁, he₁⟩ := hq₁.exists_nat hc
  obtain ⟨e₂, he₂⟩ := hq₂.exists_nat hc
  obtain ⟨f, hf, -⟩ := hc.exists_nat hB.isSolutionOn hB.exists_norm_le hB.mem_between hB.integrable
  have h2 : (e₁ + (f + 8 * m) + e₂ : ℤ) ≤ d := by
    have h2 : ((e₁ + (f + 8 * m) + e₂ : ℤ) : ℝ) ≤ d := by
      push_cast
      linarith [hc.add s s₁ s₂, hc.add s s₂ s', tendsto_nhds_unique hq h1]
    exact_mod_cast h2
  obtain rfl : m = 0 := by omega
  refine ⟨T, s₁, s₂, B, hT, hB, hf.trans_le ?_⟩
  have h3 : (f : ℤ) ≤ d := by omega
  exact_mod_cast h3

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

/-- Near the times `t i` on the end `k` the connections `A i` converge to a trajectory of dimension
at most `d`. -/
def HasEndLimit [J.Boundaryless] (W : F.Ends N ε) (l : Filter ι) (A : ι → M → FormSpace) (k : κ)
    (t : ι → ℝ) (d : ℤ) : Prop :=
  ∃ s s', ∃ d' ≤ d, ∃ B, ((), B) ∈ (N k).perturbation.problem.solutions
      ((N k).cylinder.ofDimension (N k).perturbation.problem (SliceDatum.limits s s') d') ∧
    ∀ R δ : ℝ, 0 < δ → ∀ᶠ i in l, ∃ g ∈ (N k).bundle.cylinder.gaugeGroup, ∀ p, |p.1| ≤ R →
      ‖(N k).bundle.cylinder.gaugeTransform g
        (fun p => A i ((W.endAt k).map (p.1 + ε k * t i, p.2))) p - B p‖ ≤ δ

/-- **Limits without bubbles** on the compact sets. -/
theorem IsLimitBefore.eventually_norm_sub_le [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {Λ Φ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem F.theory Λ Φ}
    {l : Filter ι} {z : ι → Λ × (M → FormSpace)} {t : ι → ℝ} {z' : Λ × (M → FormSpace)}
    {u : ∀ k, (N k).CriticalClass} (h : W.IsLimitBefore P l z t z' u 0) (ht : Tendsto t l atTop)
    (R : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in l, ∃ g ∈ F.gaugeGroup, ∀ x, W.time x ≤ R →
      ‖F.gaugeTransform g (z n).2 x - z'.2 x‖ ≤ δ := by
  filter_upwards [h.exists_isClose rfl (ENNReal.ofReal_pos.2 hδ), ht.eventually_ge_atTop R]
    with n ⟨A', hA', hAA', g, hg, h1⟩ hR
  refine ⟨g, hg, fun x hx => ?_⟩
  rw [← gaugeTransform_apply_congr g (hAA' x (hx.trans hR)), ← ENNReal.ofReal_le_ofReal_iff hδ.le,
    ofReal_norm]
  exact h1.enorm_le x (notMem_empty x)

variable {k : κ} {A : ι → M → FormSpace} {t b τ : ι → ℝ} {u x : (N k).CriticalClass}

/-- **Limits without bubbles** near times on an end. -/
private theorem eventually_norm_sub_le {l : Filter ι} {S : ι → ℝ} {s₁ s₂ : (N k).CriticalClass}
    {D : ι → ℝ × (N k).Slice → FormSpace} {B : ℝ × (N k).Slice → FormSpace}
    (h : (N k).IsTrajectoryLimit l (fun n => D n ∘ translate (N k).Slice (ε k * τ n)) S s₁ s₂ B 0)
    (hDA : ∀ n (p : ℝ × (N k).Slice), 1 ≤ ε k * p.1 → D n =ᶠ[𝓝 p] A n ∘ (W.endAt k).map)
    (hS : Tendsto S l atTop) (hτ : Tendsto τ l atTop) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in l, ∃ g ∈ (N k).bundle.cylinder.gaugeGroup, ∀ p, |p.1| ≤ R →
      ‖(N k).bundle.cylinder.gaugeTransform g
        (fun p => A n ((W.endAt k).map (p.1 + ε k * τ n, p.2))) p - B p‖ ≤ δ := by
  filter_upwards [h.exists_isClose rfl (ENNReal.ofReal_pos.2 hδ), hS.eventually_ge_atTop R,
    hτ.eventually_ge_atTop (R + 1)] with n ⟨A', hA', hAD, g, hg, h1⟩ hR hn
  refine ⟨g, hg, fun p hp => ?_⟩
  have h2 : 1 ≤ ε k * (p.1 + ε k * τ n) := by
    have h2 : -|p.1| ≤ ε k * p.1 := by
      rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h <;> rw [h]
      · linarith [neg_abs_le p.1]
      · linarith [le_abs_self p.1]
    rw [mul_add, ← mul_assoc, W.sign_mul_self]
    linarith
  have h3 : A n ((W.endAt k).map (p.1 + ε k * τ n, p.2)) = A' p :=
    (hDA n (p.1 + ε k * τ n, p.2) h2).eq_of_nhds.symm.trans (hAD p (hp.trans hR)).symm
  rw [gaugeTransform_apply_congr (A := fun p => A n ((W.endAt k).map (p.1 + ε k * τ n, p.2))) g h3,
    ← ENNReal.ofReal_le_ofReal_iff hδ.le, ofReal_norm]
  exact h1.enorm_le p (notMem_empty p)

variable [J.Boundaryless] {l : Ultrafilter ι}

/-- **Limits on the ends.**  Near given times, far from both ends of a segment of small dimension,
solutions converge to a trajectory whose dimension is not larger. -/
theorem IsSegmentBetween.hasEndLimit {q : ℝ} (h : W.IsSegmentBetween l A t b k u x q)
    (hN : (N k).IsMorse) {c : (N k).CriticalClass → (N k).CriticalClass → ℝ}
    (hc : (N k).IsGrading c)
    (hi : (N k).cylinder.HasIndices (N k).perturbation fun z => c (z (.inl 0)) (z (.inr 0)))
    (hqd : 8 * q + (if 0 < ε k then c u x else c x u) ≤ d) (hd : d ≤ 7) (hτ : Tendsto τ l atTop)
    (hτt : Tendsto (fun n => τ n - t n) l atTop) (hτb : Tendsto (fun n => b n - τ n) l atTop) :
    W.HasEndLimit l A k τ d := by
  have := hN.connectedSpace
  obtain ⟨D, hDA, h⟩ := h
  obtain ⟨S, s₁, s₂, B, hS, hB, hBd⟩ : ∃ (S : ι → ℝ) (s₁ s₂ : (N k).CriticalClass)
      (B : ℝ × (N k).Slice → FormSpace), Tendsto S l atTop ∧ (N k).IsTrajectoryLimit l
        (fun n => D n ∘ translate (N k).Slice (ε k * τ n)) S s₁ s₂ B 0 ∧
          8 * (N k).bundle.cylinder.charge B + c s₁ s₂ ≤ d := by
    split_ifs at h hqd with hk
    · have hk : ε k = 1 :=
        (mul_self_eq_one_iff.1 (W.sign_mul_self k)).resolve_right (by rintro h'; linarith)
      simp only [hk, one_mul]
      exact h.1.exists_trajectory_le hN.isRegular hc hτt hτb h.2 hqd hd
    · have hk : ε k = -1 :=
        (mul_self_eq_one_iff.1 (W.sign_mul_self k)).resolve_left (by rintro h'; linarith)
      simp only [hk, neg_one_mul]
      exact h.1.exists_trajectory_le hN.isRegular hc (hτb.congr fun n => by ring)
        (hτt.congr fun n => by ring) h.2 hqd hd
  obtain ⟨d', hd', h1⟩ := hN.exists_mem_solutions hi hB.isSolutionOn hB.exists_norm_le
    hB.mem_between hBd
  exact ⟨s₁, s₂, d', hd', B, h1, fun R δ => eventually_norm_sub_le hB hDA hS hτ R⟩

section Regular

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {P : Perturbation F} {Z : Set κ} {b b' : ι → ℝ} {A A' : ι → M → FormSpace}
  {l : Filter ι}

/-- Up to the times `b i` of the ends in `Z` the connections `A i` have bounded energy.  They
converge on the compact sets to a solution of dimension at most `d`, and also near times which tend
to infinity on an end, far before the times `b i` if the end is in `Z`. -/
structure HasSmallLimits (W : F.Ends N ε) (P : Perturbation F) (l : Filter ι) (Z : Set κ)
    (b : ι → ℝ) (A : ι → M → FormSpace) (d : ℤ) : Prop where
  exists_lintegral_le : ∃ C : ℝ≥0, ∀ᶠ i in l,
    ∫⁻ x in W.beforeOn Z (b i), F.endDensity W.time (A i) x ∂T.volume ≤ C
  exists_limit : ∃ y, ∃ d' ≤ d, ∃ B, ((), B) ∈ P.problem.solutions (W.ofDimension P.problem y d') ∧
    ∀ R δ : ℝ, 0 < δ → ∀ᶠ i in l, ∃ g ∈ F.gaugeGroup,
      ∀ x, W.time x ≤ R → ‖F.gaugeTransform g (A i) x - B x‖ ≤ δ
  hasEndLimit {k : κ} {t : ι → ℝ} : Tendsto t l atTop →
    (k ∈ Z → Tendsto (fun i => b i - t i) l atTop) → W.HasEndLimit l A k t d

/-- Connections which are the same in the end have the same limits. -/
theorem HasSmallLimits.congr (h : W.HasSmallLimits P l Z b A d) (hb : b =ᶠ[l] b')
    (hA : A =ᶠ[l] A') : W.HasSmallLimits P l Z b' A' d where
  exists_lintegral_le := h.exists_lintegral_le.imp fun C hC => by
    filter_upwards [hC, hb, hA] with i h1 h2 h3
    rwa [← h2, ← h3]
  exists_limit := by
    obtain ⟨y, d', hd', B, hB, h1⟩ := h.exists_limit
    refine ⟨y, d', hd', B, hB, fun R δ hδ => ?_⟩
    filter_upwards [h1 R δ hδ, hA] with i h2 h3
    rwa [← h3]
  hasEndLimit ht hbt := by
    obtain ⟨s, s', d', hd', B, hB, h1⟩ := h.hasEndLimit ht fun hk => (hbt hk).congr' (by
      filter_upwards [hb] with i hi
      rw [hi])
    refine ⟨s, s', d', hd', B, hB, fun R δ hδ => ?_⟩
    filter_upwards [h1 R δ hδ, hA] with i h2 h3
    rwa [← h3]

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- **Sets of connections whose sequences have limits of small dimension** have regular limits. -/
theorem IsRegularUpTo.hasLimitsBefore (hW : W.IsRegularUpTo P d) [l.IsCountablyGenerated]
    (hb : Tendsto b l atTop) {K : ι → Set (M → FormSpace)}
    (hK : ∀ i, ∀ A ∈ K i, F.IsConnection A ∧ ∀ x ∈ W.beforeOn Z (b i), P.equation A x = 0)
    (h : ∀ (i : ℕ → ι) (A : ℕ → M → FormSpace), Tendsto i (hyperfilter ℕ) l →
      (∀ n, A n ∈ K (i n)) → W.HasSmallLimits P (hyperfilter ℕ) Z (b ∘ i) A d) :
    W.HasLimitsBefore l P Z b K where
  tendsto := hb
  isConnection hA := (hK _ _ hA).1
  equation_eq_zero hA := (hK _ _ hA).2
  exists_lintegral_le := by
    by_contra! h1
    obtain ⟨i, hi, h2⟩ := exists_seq_of_frequently fun n : ℕ => h1 n
    choose A hA hn using h2
    obtain ⟨C, hC⟩ := (h i A hi hA).exists_lintegral_le
    obtain ⟨n, h3, h4⟩ := (hC.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop ⌈C⌉₊))).exists
    refine (hn n).not_ge (h3.trans ?_)
    exact_mod_cast (Nat.le_ceil C).trans (Nat.cast_le.2 h4)
  exists_limit hi hA := by
    obtain ⟨y, d', hd', B, hB, h1⟩ := (h _ _ hi hA).exists_limit
    exact ⟨B, P.isOntoAt (hW.isRegularTo y) ⟨hB.1, hB.2.1⟩ hB.2.2 hd', h1⟩
  exists_limit_far {i A k t} hi hA ht hbt := by
    obtain ⟨s, s', d', hd', B, hB, h1⟩ := (h i A hi hA).hasEndLimit ht hbt
    exact ⟨B, (N k).perturbation.isOntoAt (hW.isRegularTo_perturbation k s s') ⟨hB.1, hB.2.1⟩
      hB.2.2 hd', h1⟩

end Regular

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
