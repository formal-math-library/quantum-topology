/-
Sequences of solutions of dimension one lose at most one trajectory.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Number
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CylinderEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Chain
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Grading
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Limit
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Near
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Segment
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Close
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Breaks
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Condition
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Number
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Solution
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.End
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Transform
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Volume
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Jets
import Canon.Lemmas.FurtherProofs.Orbifold.Space
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symbol

/-!
# Limits of solutions of small dimension

Let the dimensions of the solutions on a four-manifold with ends and those of the trajectories at
the ends be given by their charges and their limits.  In a broken limit the dimensions and the index
of the bubbles add up.  So a sequence of solutions of dimension zero has a subsequence which
converges, and one of dimension one has a subsequence which converges or loses one trajectory, if
the number of conditions is small.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsGrading P U c₀ c`: the numbers `c₀ x` and
  the charges give the dimensions of the solutions with the limits `x` and parameters in `U`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsGrading.exists_eq_add`: the dimensions of
  a broken limit.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsGrading.breaksAtMostOnce`: solutions of
  dimension one.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (timeSlice translate)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {ι : Type*} {l : Filter ι}

/-- **Chains of dimension one** are near their limits off the time at which they have their
trajectory. -/
theorem SliceDatum.IsChain.exists_isNear {N : SliceDatum J}
    {c : N.CriticalClass → N.CriticalClass → ℝ} (hc : N.IsGrading c)
    {A : ι → ℝ × N.Slice → FormSpace} {a b : ι → ℝ} {s s' : N.CriticalClass} {q : ℝ}
    (h : N.IsChain l A b s' a s q) (h1 : 4 * q + c s s' = 1) :
    s ≠ s' ∧ ∃ t : ι → ℝ, (∀ᶠ n in l, a n ≤ t n ∧ t n ≤ b n) ∧ ∀ δ > 0, ∃ R, ∀ᶠ n in l,
      (∀ r ∈ Icc (a n) (t n - R), N.IsNear δ (timeSlice (A n) r) s) ∧
        ∀ r ∈ Icc (t n + R) (b n), N.IsNear δ (timeSlice (A n) r) s' := by
  obtain ⟨hs, t, T, B, hT, h2, hB, h3⟩ := h.exists_trajectory hc h1
  refine ⟨hs, t, ?_, fun δ hδ => ?_⟩
  · filter_upwards [h2.le, h3.le, hT.eventually_ge_atTop 0] with n h2 h3 hT
    exact ⟨by linarith, by linarith⟩
  obtain ⟨R, hR⟩ := hB.exists_isNear hδ
  refine ⟨R, ?_⟩
  have h4 (n : ι) (r : ℝ) :
      timeSlice (A n ∘ translate N.Slice (t n)) (r - t n) = timeSlice (A n) r := by
    conv_rhs => rw [← sub_add_cancel r (t n)]
    rfl
  filter_upwards [hR, h2.isNear hδ, h3.isNear hδ] with n hn h2 h3
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rcases le_total r (t n - T n) with h | h
    · exact h2 r ⟨hr.1, h⟩
    · rw [← h4]
      exact hn.1 _ ⟨by linarith, by linarith [hr.2]⟩
  · rcases le_total (t n + T n) r with h | h
    · exact h3 r ⟨h, hr.2⟩
    · rw [← h4]
      exact hn.2 _ ⟨by linarith [hr.1], by linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

/-- Subsequences with countably many properties. -/
private theorem exists_strictMono {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {Q : ℕ → ℕ → Prop}
    (hQ : ∀ i, ∀ᶠ n in l, Q i n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∀ᶠ n in atTop, Q i (φ n) := by
  obtain ⟨φ, hφ, h⟩ := extraction_forall_of_frequently (P := fun j n => ∀ i ≤ j, Q i n) fun j =>
    ((eventually_all_finite (finite_Iic j)).2 fun i _ => hQ i).frequently.filter_mono hl
  exact ⟨φ, hφ, fun i => (eventually_ge_atTop i).mono fun n hn => h n i hn⟩

namespace QuaternionBundle.Ends

open FurtherProofs.InstantonKnot (timeSlice translate)

section Ends

variable {A : ι → M → FormSpace} {t : ι → ℝ} {k : κ} {s s' : (N k).CriticalClass} {q : ℝ}
  {c : (N k).CriticalClass → (N k).CriticalClass → ℝ}

/-- The signs of the times. -/
private theorem sign_eq (W : F.Ends N ε) (k : κ) : ε k = if 0 < ε k then 1 else -1 := by
  split_ifs with h
  · exact (mul_self_eq_one_iff.1 (W.sign_mul_self k)).resolve_right (by rintro h'; linarith)
  · exact (mul_self_eq_one_iff.1 (W.sign_mul_self k)).resolve_left (by rintro h'; linarith)

/-- **Ends of dimension zero** are near their limits. -/
theorem IsBrokenAfter.eventually_isNearAfter (h : W.IsBrokenAfter l A t k s s' q)
    (ht : Tendsto t l atTop) (hc : (N k).IsGrading c)
    (h0 : 4 * q + (if 0 < ε k then c s s' else c s' s) = 0) :
    s = s' ∧ q = 0 ∧ ∀ δ > 0, ∀ᶠ n in l, W.IsNearAfter (A n) k s' δ (t n) := by
  obtain ⟨B, b, hBA, hb, h⟩ := h
  have hS (n : ι) (r : ℝ) (hr : 1 ≤ ε k * r) :
      timeSlice (B n) r = (W.toEnd k).slice (A n) r := funext fun y => by
    rw [timeSlice]
    simp only [hBA n (r, y) hr]
    rfl
  have hε := W.sign_eq k
  have hss := hc.add s s s
  split_ifs at h h0 hε with hk
  · obtain ⟨rfl, h1⟩ := h.isCalmBetween hc h0
    refine ⟨rfl, by linarith, fun δ hδ => ?_⟩
    filter_upwards [hb δ hδ, h1.isNear hδ, ht.eventually_ge_atTop 1] with n hn h1 ht r hr
    rcases le_total (b n) (ε k * r) with h2 | h2
    · exact hn r h2
    · rw [← hS n r (ht.trans hr)]
      rw [hε, one_mul] at hr h2
      exact h1 r ⟨hr, h2⟩
  · obtain ⟨rfl, h1⟩ := h.isCalmBetween hc h0
    refine ⟨rfl, by linarith, fun δ hδ => ?_⟩
    filter_upwards [hb δ hδ, h1.isNear hδ, ht.eventually_ge_atTop 1] with n hn h1 ht r hr
    rcases le_total (b n) (ε k * r) with h2 | h2
    · exact hn r h2
    · rw [← hS n r (ht.trans hr)]
      rw [hε, neg_one_mul] at hr h2
      exact h1 r ⟨by linarith, by linarith⟩

/-- **Ends of dimension one** are near their limits off the time at which they have their
trajectory. -/
theorem IsBrokenAfter.exists_isNearAfter (h : W.IsBrokenAfter l A t k s s' q)
    (ht : Tendsto t l atTop) (hc : (N k).IsGrading c)
    (h0 : 4 * q + (if 0 < ε k then c s s' else c s' s) = 1) :
    s ≠ s' ∧ ∃ τ : ι → ℝ, Tendsto τ l atTop ∧ ∀ δ > 0, ∃ R, ∀ᶠ n in l,
      W.IsNearAfter (A n) k s' δ (τ n + R) ∧ ∀ r, t n ≤ ε k * r → ε k * r ≤ τ n - R →
        (N k).IsNear δ ((W.toEnd k).slice (A n) r) s := by
  obtain ⟨B, b, hBA, hb, h⟩ := h
  have hS (n : ι) (r : ℝ) (hr : 1 ≤ ε k * r) :
      timeSlice (B n) r = (W.toEnd k).slice (A n) r := funext fun y => by
    rw [timeSlice]
    simp only [hBA n (r, y) hr]
    rfl
  have hε := W.sign_eq k
  split_ifs at h h0 hε with hk
  · obtain ⟨hs, τ, hτ, h1⟩ := h.exists_isNear hc h0
    refine ⟨hs, τ, tendsto_atTop_mono' l (hτ.mono fun n hn => hn.1) ht, fun δ hδ => ?_⟩
    obtain ⟨R, hR⟩ := h1 δ hδ
    refine ⟨max R 0, ?_⟩
    filter_upwards [hb δ hδ, hR, ht.eventually_ge_atTop 1, hτ] with n hn hR ht hτ
    refine ⟨fun r hr => ?_, fun r hr hr' => ?_⟩
    · rcases le_total (b n) (ε k * r) with h2 | h2
      · exact hn r h2
      · rw [← hS n r (by linarith [le_max_right R 0])]
        rw [hε, one_mul] at hr h2
        exact hR.2 r ⟨by linarith [le_max_left R 0], h2⟩
    · rw [← hS n r (ht.trans hr)]
      rw [hε, one_mul] at hr hr'
      exact hR.1 r ⟨hr, by linarith [le_max_left R 0]⟩
  · obtain ⟨hs, τ, hτ, h1⟩ := h.exists_isNear hc h0
    refine ⟨hs.symm, fun n => -τ n,
      tendsto_atTop_mono' l (hτ.mono fun n hn => by linarith [hn.2]) ht, fun δ hδ => ?_⟩
    obtain ⟨R, hR⟩ := h1 δ hδ
    refine ⟨max R 0, ?_⟩
    filter_upwards [hb δ hδ, hR, ht.eventually_ge_atTop 1, hτ] with n hn hR ht hτ
    refine ⟨fun r hr => ?_, fun r hr hr' => ?_⟩
    · rcases le_total (b n) (ε k * r) with h2 | h2
      · exact hn r h2
      · rw [← hS n r (by linarith [le_max_right R 0])]
        rw [hε, neg_one_mul] at hr h2
        exact hR.1 r ⟨by linarith, by linarith [le_max_left R 0]⟩
    · rw [← hS n r (ht.trans hr)]
      rw [hε, neg_one_mul] at hr hr'
      exact hR.2 r ⟨by linarith [le_max_left R 0], by linarith⟩

/-- **The dimension of an end.** -/
theorem IsBrokenAfter.exists_nat (h : W.IsBrokenAfter l A t k s s' q) (hc : (N k).IsGrading c) :
    ∃ d : ℕ, 4 * q + (if 0 < ε k then c s s' else c s' s) = d := by
  obtain ⟨B, b, -, -, h⟩ := h
  split_ifs at h ⊢ <;> exact h.exists_nat hc

end Ends

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {P : Problem F.theory Λ Φ} {U : Set Λ} {x u : ∀ k, (N k).CriticalClass} {z' : Λ × (M → FormSpace)}
  {m ν : ℕ} {q : κ → ℝ}

/-- **Limits without bubbles** satisfy the same conditions. -/
theorem IsLimitBefore.condition_eq_zero [T2Space M] [l.NeBot]
    {z : ι → Λ × (M → FormSpace)} {t : ι → ℝ}
    (h : W.IsLimitBefore P l z t z' u 0) (ht : Tendsto t l atTop)
    (hP : F.theory.IsCondition P.condition) (hz : ∀ᶠ n in l, ∃ B, F.theory.IsField B ∧
      (∀ x, W.time x ≤ t n → B x = (z n).2 x) ∧ P.condition (z n).1 B = 0) :
    P.condition z'.1 z'.2 = 0 := by
  obtain ⟨K, hK, hC⟩ := hP.exists_isCompact
  by_contra h0
  obtain ⟨δ, hδ, h1⟩ := hC z'.1 z'.2 h.isField _ (norm_pos_iff.2 h0)
  obtain ⟨R, hR⟩ := (hK.image W.isEndSystem.contMDiff.continuous).bddAbove
  obtain ⟨n, ⟨A, hA, hAz, g, hg, hc⟩, hn, ht, B, hB, hBz, hB0⟩ := ((h.exists_isClose rfl
    (ENNReal.ofReal_pos.2 (half_pos hδ))).and ((Metric.tendsto_nhds.1 h.tendsto_fst δ hδ).and
      ((ht.eventually_ge_atTop R).and hz))).exists
  have h2 : P.condition (z n).1 A = 0 := by
    by_contra h2
    obtain ⟨δ, hδ, h3⟩ := hC (z n).1 B hB _ (norm_pos_iff.2 h2)
    have h4 := h3 (z n).1 A hA (by simpa) fun x hx => by
      have h5 := (hR (mem_image_of_mem _ hx)).trans ht
      rwa [hAz x h5, hBz x h5, sub_self, norm_zero]
    rw [hB0, sub_zero] at h4
    exact h4.false
  have h3 := h1 (z n).1 (F.gaugeTransform g A) ?_ (by rwa [← dist_eq_norm]) fun x _ => ?_
  · rw [← hP.eq_of_isGaugeEquivalent _ hA ⟨g, hg, rfl⟩, h2, zero_sub, norm_neg] at h3
    exact h3.false
  · obtain ⟨C, hC⟩ := hc.exists_norm_le
    obtain ⟨C', hC'⟩ := h.isField.2
    exact ⟨hA.1.gaugeTransform hg, C + C', fun x => (norm_le_norm_sub_add _ (z'.2 x)).trans
      (add_le_add (hC x) (hC' x))⟩
  · have h4 := hc.enorm_le x (notMem_empty x)
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (half_pos hδ).le] at h4
    exact h4.trans_lt (half_lt_self hδ)

variable (W P U) in
/-- A solution of the equation with the limits `x` has the dimension `4 q + c₀ x`, where `q` is its
charge, if its parameter is in `U`.  The dimension is not negative if the conditions are satisfied,
and in any case at least minus their number.  The numbers `c k` give the dimensions of the
trajectories at the end `k`. -/
structure IsGrading (c₀ : (∀ k, (N k).CriticalClass) → ℝ)
    (c : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℝ) : Prop where
  isGrading (k : κ) : (N k).IsGrading (c k)
  eq_add (x y : ∀ k, (N k).CriticalClass) :
    c₀ y = c₀ x + ∑ᶠ k, if 0 < ε k then c k (x k) (y k) else c k (y k) (x k)
  exists_int {z : Λ × (M → FormSpace)} {x : ∀ k, (N k).CriticalClass} : z.1 ∈ U →
    F.theory.IsField z.2 → P.equation z = 0 → z.2 ∈ W.withLimits x →
      ∃ d : ℤ, P.HasDimension z d ∧ d = 4 * F.charge z.2 + c₀ x ∧ -(finrank ℝ Φ : ℤ) ≤ d ∧
        (P.condition z.1 z.2 = 0 → 0 ≤ d)

/-- **The dimension is determined.** -/
theorem hasDimension_eq {z : Λ × (M → FormSpace)} {d d' : ℤ} (h : P.HasDimension z d)
    (h' : P.HasDimension z d') : d = d' := by
  obtain ⟨L, hL, -, rfl⟩ := h
  obtain ⟨L', hL', -, rfl⟩ := h'
  rw [hL.eq hL']

namespace IsGrading

open FurtherProofs.InstantonKnot (timeSlice translate)

variable {c₀ : (∀ k, (N k).CriticalClass) → ℝ}
  {c : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℝ} (hW : W.IsGrading P U c₀ c)
include hW

variable [Finite κ]

/-- **The dimensions of a broken limit** and the index of the bubbles add up. -/
theorem exists_eq_add [l.NeBot] (hU : IsClosed U) {z : ι → Λ × (M → FormSpace)}
    (h : W.IsBrokenLimit P l z x z' u m q) {d₀ : ℤ}
    (hz : ∀ n, z n ∈ P.solutions (W.ofDimension P x d₀) ∧ (z n).1 ∈ U) :
    ∃ (d : ℤ) (e : κ → ℕ), P.HasDimension z' d ∧ -(finrank ℝ Φ : ℤ) ≤ d ∧
      (P.condition z'.1 z'.2 = 0 → 0 ≤ d) ∧
      (∀ k, 4 * q k + (if 0 < ε k then c k (u k) (x k) else c k (x k) (u k)) = e k) ∧
        d₀ = d + m + ∑ᶠ k, (e k : ℤ) := by
  have := Fintype.ofFinite κ
  obtain ⟨t, -, h1, h2⟩ := h.exists_isLimitBefore
  choose e he using fun k => (h2 k).exists_nat (hW.isGrading k)
  obtain ⟨d, hd, hdq, h3, h4⟩ := hW.exists_int (hU.mem_of_tendsto h1.tendsto_fst
    (.of_forall fun n => (hz n).2)) h1.isField h1.equation_eq_zero h1.mem_withLimits
  refine ⟨d, e, hd, h3, h4, he, ?_⟩
  have h5 (n : ι) : F.charge (z n).2 = (d₀ - c₀ x) / 4 := by
    obtain ⟨d, hd, hdq, -⟩ := hW.exists_int (hz n).2 (hz n).1.1.isField (hz n).1.1.equation_eq_zero
      (hz n).1.2.1
    rw [hasDimension_eq (hz n).1.2.2 hd]
    linarith
  have h6 := h.tendsto_charge
  simp only [h5] at h6
  have h7 := tendsto_nhds_unique tendsto_const_nhds h6
  have h8 := hW.eq_add u x
  rw [finsum_eq_sum_of_fintype] at h7 h8 ⊢
  have h9 := Finset.sum_congr (rfl : (Finset.univ : Finset κ) = Finset.univ) fun k _ => he k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h9
  have h10 : (d₀ : ℝ) = ((d + m + ∑ k, (e k : ℤ) : ℤ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h10

/-- **Broken limits of small dimension** have no bubbles. -/
private theorem exists_of_lt [T2Space M] [l.NeBot]
    (hP : F.theory.IsCondition P.condition) (hU : IsClosed U) {z : ι → Λ × (M → FormSpace)}
    (h : W.IsBrokenLimit P l z x z' u m q) (hm : ν ∣ m) {d₀ : ℤ} (hd₀ : d₀ + finrank ℝ Φ < ν)
    (hz : ∀ n, z n ∈ P.solutions (W.ofDimension P x d₀) ∧ (z n).1 ∈ U) :
    m = 0 ∧ ∃ (d : ℤ) (e : κ → ℕ), z' ∈ P.solutions (W.ofDimension P u d) ∧ 0 ≤ d ∧
      (∀ k, 4 * q k + (if 0 < ε k then c k (u k) (x k) else c k (x k) (u k)) = e k) ∧
        d₀ = d + ∑ᶠ k, (e k : ℤ) := by
  obtain ⟨d, e, hd, h6, hd0, he, hde⟩ := hW.exists_eq_add hU h hz
  have h1 : 0 ≤ ∑ᶠ k, (e k : ℤ) := finsum_nonneg fun k => Int.natCast_nonneg _
  obtain rfl : m = 0 := by
    by_contra h0
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hm
    omega
  obtain ⟨t, ht, h2, -⟩ := h.exists_isLimitBefore
  have h3 := h2.condition_eq_zero ht hP (.of_forall fun n =>
    ⟨_, (hz n).1.1.isField, fun _ _ => rfl, (hz n).1.1.condition_eq_zero⟩)
  exact ⟨rfl, d, e, ⟨⟨h2.isField, h2.equation_eq_zero, h3⟩, h2.mem_withLimits, hd⟩, hd0 h3, he,
    by simpa using hde⟩

/-- **Broken limits which lose nothing** are limits. -/
private theorem exists_isClose {z : ι → Λ × (M → FormSpace)}
    (h : W.IsBrokenLimit P l z x z' u 0 q)
    (he : ∀ k, 4 * q k + (if 0 < ε k then c k (u k) (x k) else c k (x k) (u k)) = 0) :
    u = x ∧ (∀ δ > 0, ∀ᶠ n in l, ∃ g ∈ F.gaugeGroup,
      T.IsClose ∅ (F.gaugeTransform g (z n).2) z'.2 δ) ∧
        ∀ δ > 0, ∃ R, ∀ᶠ n in l, ∀ k, W.IsNearAfter (z n).2 k (x k) δ R := by
  obtain ⟨t, ht, h1, h2⟩ := h.exists_isLimitBefore
  have h3 (k : κ) := (h2 k).eventually_isNearAfter ht (hW.isGrading k) (he k)
  obtain rfl : u = x := funext fun k => (h3 k).1
  refine ⟨rfl, fun δ hδ => h.exists_isClose rfl rfl (funext fun k => (h3 k).2.1) hδ,
    fun δ hδ => ?_⟩
  obtain ⟨R, hR⟩ := h1.exists_isNear hδ
  refine ⟨R, ?_⟩
  filter_upwards [hR, eventually_all.2 fun k => (h3 k).2.2 δ hδ] with n hn h3 k r hr
  exact (le_total (ε k * r) (t n)).elim (hn k r hr) (h3 k r)

open Classical in
/-- **Broken limits which lose one dimension** lose one trajectory. -/
private theorem exists_isNearAfter {z : ι → Λ × (M → FormSpace)}
    (h : W.IsBrokenLimit P l z x z' u 0 q) {k : κ}
    (he : ∀ j, 4 * q j + (if 0 < ε j then c j (u j) (x j) else c j (x j) (u j)) =
      if j = k then 1 else 0) :
    u k ≠ x k ∧ (∀ j ≠ k, u j = x j) ∧ ∃ τ : ι → ℝ, Tendsto τ l atTop ∧ ∀ δ > 0, ∃ R, ∀ᶠ n in l,
      (∀ j ≠ k, W.IsNearAfter (z n).2 j (x j) δ R) ∧ W.IsNearAfter (z n).2 k (x k) δ (τ n + R) ∧
        ∀ t, R ≤ ε k * t → ε k * t ≤ τ n - R →
          (N k).IsNear δ ((W.toEnd k).slice (z n).2 t) (u k) := by
  obtain ⟨t, ht, h1, h2⟩ := h.exists_isLimitBefore
  obtain ⟨hk, τ, hτ, h3⟩ := (h2 k).exists_isNearAfter ht (hW.isGrading k) (by simpa using he k)
  have h4 (j : κ) (hj : j ≠ k) := (h2 j).eventually_isNearAfter ht (hW.isGrading j)
    (by simpa [hj] using he j)
  refine ⟨hk, fun j hj => (h4 j hj).1, τ, hτ, fun δ hδ => ?_⟩
  obtain ⟨R, hR⟩ := h1.exists_isNear hδ
  obtain ⟨R', hR'⟩ := h3 δ hδ
  refine ⟨max R R', ?_⟩
  filter_upwards [hR, hR', eventually_all.2 fun j => eventually_all.2 fun hj : j ≠ k =>
    (h4 j hj).2.2 δ hδ] with n hn hn' h5
  refine ⟨fun j hj r hr => ?_, fun r hr => ?_, fun r hr hr' => ?_⟩
  · refine (le_total (ε j * r) (t n)).elim (fun h => ?_) (h5 j hj r)
    rw [← (h4 j hj).1]
    exact hn j r ((le_max_left _ _).trans hr) h
  · exact hn'.1 r (by linarith [le_max_right R R'])
  · exact (le_total (ε k * r) (t n)).elim (hn k r ((le_max_left _ _).trans hr)) fun h =>
      hn'.2 r h (by linarith [le_max_right R R'])

variable [T2Space M] (hP : F.theory.IsCondition P.condition) (hU : IsClosed U)
include hP hU

/-- **Solutions of dimension zero** have convergent subsequences. -/
theorem exists_tendsto (hν : finrank ℝ Φ < ν) (h : ∀ z : ℕ → Λ × (M → FormSpace),
      (∀ n, z n ∈ P.solutions (W.ofDimension P x 0) ∧ (z n).1 ∈ U) →
        ∃ z' u m q, ν ∣ m ∧ W.IsBrokenLimit P (hyperfilter ℕ) z x z' u m q)
    {z : ℕ → Λ × (M → FormSpace)}
    (hz : ∀ n, z n ∈ P.solutions (W.ofDimension P x 0) ∧ (z n).1 ∈ U) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z' ∈ P.solutions (W.ofDimension P x 0), z'.1 ∈ U ∧
      Tendsto (fun n => (z (φ n)).1) atTop (𝓝 z'.1) ∧ ∀ δ > 0, ∀ᶠ n in atTop,
        ∃ g ∈ F.gaugeGroup, T.IsClose ∅ (F.gaugeTransform g (z (φ n)).2) z'.2 δ := by
  obtain ⟨z', u, m, q, hm, hl⟩ := h z hz
  obtain ⟨rfl, d, e, hd, hd0, he, hde⟩ := hW.exists_of_lt hP hU hl hm (by omega) hz
  have := Fintype.ofFinite κ
  rw [finsum_eq_sum_of_fintype] at hde
  have h1 : 0 ≤ ∑ k, (e k : ℤ) := Finset.sum_nonneg fun k _ => Int.natCast_nonneg _
  have h2 : ∀ k, e k = 0 := fun k => by
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Int.natCast_nonneg (e k)).1
      (show ∑ k, (e k : ℤ) = 0 by omega) k (Finset.mem_univ k)
    exact_mod_cast h2
  obtain ⟨rfl, h3, -⟩ := hW.exists_isClose hl fun k => by rw [he, h2, Nat.cast_zero]
  obtain rfl : d = 0 := by omega
  obtain ⟨t, -, h4, -⟩ := hl.exists_isLimitBefore
  obtain ⟨φ, hφ, hφl⟩ := exists_strictMono Nat.hyperfilter_le_atTop
    (Q := fun i n => dist (z n).1 z'.1 < 1 / (i + 1) ∧ ∃ g ∈ F.gaugeGroup,
      T.IsClose ∅ (F.gaugeTransform g (z n).2) z'.2 (i + 1)⁻¹) fun i =>
    ((Metric.tendsto_nhds.1 h4.tendsto_fst _ Nat.one_div_pos_of_nat).and (h3 _ (by simp)))
  refine ⟨φ, hφ, z', hd, hU.mem_of_tendsto h4.tendsto_fst (.of_forall fun n => (hz n).2),
    Metric.tendsto_nhds.2 fun δ hδ => ?_, fun δ hδ => ?_⟩
  · obtain ⟨i, hi⟩ := exists_nat_one_div_lt hδ
    exact (hφl i).mono fun n hn => hn.1.trans hi
  · obtain ⟨i, hi⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
    refine (hφl i).mono fun n hn => hn.2.imp fun g hg => ⟨hg.1, hg.2.mono subset_rfl ?_⟩
    exact (ENNReal.inv_le_inv.2 le_self_add).trans hi.le

/-- **Solutions of dimension one** have subsequences which converge or lose exactly one
trajectory. -/
theorem breaksAtMostOnce (hν : finrank ℝ Φ + 1 < ν) (h : ∀ z : ℕ → Λ × (M → FormSpace),
      (∀ n, z n ∈ P.solutions (W.ofDimension P x 1) ∧ (z n).1 ∈ U) →
        ∃ z' u m q, ν ∣ m ∧ W.IsBrokenLimit P (hyperfilter ℕ) z x z' u m q) :
    W.BreaksAtMostOnce P U x := by
  intro z hz
  obtain ⟨z', u, m, q, hm, hl⟩ := h z hz
  obtain ⟨rfl, d, e, hd, hd0, he, hde⟩ := hW.exists_of_lt hP hU hl hm (by omega) hz
  have := Fintype.ofFinite κ
  rw [finsum_eq_sum_of_fintype] at hde
  obtain ⟨t, -, h4, -⟩ := hl.exists_isLimitBefore
  have hdist (i : ℕ) := Metric.tendsto_nhds.1 h4.tendsto_fst (1 / (i + 1)) Nat.one_div_pos_of_nat
  have htends {φ : ℕ → ℕ} (h : ∀ i : ℕ, ∀ᶠ n in atTop, dist (z (φ n)).1 z'.1 < 1 / (i + 1)) :
      Tendsto (fun n => (z (φ n)).1) atTop (𝓝 z'.1) := Metric.tendsto_nhds.2 fun δ hδ => by
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt hδ
    exact (h i).mono fun n hn => hn.trans hi
  by_cases hk : ∃ k, e k ≠ 0
  · obtain ⟨k, hk⟩ := hk
    classical
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hde
    have h1 : 0 ≤ ∑ j ∈ Finset.univ.erase k, (e j : ℤ) :=
      Finset.sum_nonneg fun k _ => Int.natCast_nonneg _
    obtain rfl : d = 0 := by omega
    have h2 (j : κ) : e j = if j = k then 1 else 0 := by
      split_ifs with hj
      · subst hj
        omega
      · have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Int.natCast_nonneg (e k)).1
          (show ∑ j ∈ Finset.univ.erase k, (e j : ℤ) = 0 by omega) j (by simp [hj])
        exact_mod_cast h2
    obtain ⟨hne, hu, τ, hτ, h3⟩ := hW.exists_isNearAfter hl (k := k) fun j => by
      rw [he, h2]
      split_ifs <;> simp
    choose R hR using fun i : ℕ => h3 (1 / (i + 1)) Nat.one_div_pos_of_nat
    obtain ⟨φ, hφ, hφl⟩ := exists_strictMono Nat.hyperfilter_le_atTop
      fun i : ℕ => (hdist i).and ((hτ.eventually_ge_atTop i).and (hR i))
    refine ⟨φ, hφ, z', htends fun i => (hφl i).mono fun n hn => hn.1, .inr ⟨k, u k, τ ∘ φ, hne, ?_,
      tendsto_atTop.2 fun b => ?_, fun {δ} hδ => ?_⟩⟩
    · have h4 : Function.update x k (u k) = u := funext fun j => by
        rcases eq_or_ne j k with rfl | hj
        · simp
        · simp [hj, hu j hj]
      rwa [h4]
    · obtain ⟨i, hi⟩ := exists_nat_ge b
      exact (hφl i).mono fun n hn => hi.trans hn.2.1
    · obtain ⟨i, hi⟩ := exists_nat_one_div_lt hδ
      refine ⟨R i, (hφl i).mono fun n ⟨_, _, h1, h2, h3⟩ => ⟨fun j hj t ht => ?_, fun t ht => ?_,
        fun t ht ht' => ?_⟩⟩
      exacts [(h1 j hj t ht).mono hi.le, (h2 t ht).mono hi.le, (h3 t ht ht').mono hi.le]
  · push Not at hk
    obtain ⟨rfl, h3, h5⟩ := hW.exists_isClose hl fun k => by rw [he, hk, Nat.cast_zero]
    obtain rfl : d = 1 := by simpa [hk] using hde.symm
    choose R hR using fun i : ℕ => h5 (1 / (i + 1)) Nat.one_div_pos_of_nat
    obtain ⟨φ, hφ, hφl⟩ := exists_strictMono Nat.hyperfilter_le_atTop
      fun i : ℕ => (hdist i).and ((h3 (i + 1 : ℝ≥0∞)⁻¹ (by simp)).and (hR i))
    refine ⟨φ, hφ, z', htends fun i => (hφl i).mono fun n hn => hn.1, .inl ⟨hd, fun {δ} hδ => ?_,
      fun {δ} hδ => ?_⟩⟩
    · obtain ⟨i, hi⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
      refine (hφl i).mono fun n hn => hn.2.1.imp fun g hg => ⟨hg.1, hg.2.mono subset_rfl ?_⟩
      exact (ENNReal.inv_le_inv.2 le_self_add).trans hi.le
    · obtain ⟨i, hi⟩ := exists_nat_one_div_lt hδ
      exact ⟨R i, (hφl i).mono fun n hn k t ht => (hn.2.2 k t ht).mono hi.le⟩

end IsGrading

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
