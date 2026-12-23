/-
Broken limits at many times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Grading
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Limit

/-!
# Broken limits at many times

A chain of trajectories of dimension `d` has at most `d` trajectories and bubbles.  So the
connections which break into it are near a critical class at one of more than `d` times which are
far from each other.  The dimensions of the parts of the chain before and after this time are given
by the degrees of the classes, modulo eight.

## Main definition

* `FurtherProofs.InstantonKnot.SliceDatum.IsDegree c δ`: the numbers `δ` give the dimensions of
  the trajectories modulo eight.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.IsChain.exists_forall_isNear`: chains.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsBrokenLimit.exists_forall_isNear`: the ends
  of a four-manifold.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {ι : Type*} {l : Ultrafilter ι}

namespace SliceDatum

variable {N : SliceDatum J}

variable (N) in
/-- The dimension of a trajectory is the difference of the degrees `δ` of its limits modulo eight,
if the numbers `c` and the charges give the dimensions. -/
def IsDegree (c : N.CriticalClass → N.CriticalClass → ℝ) (δ : N.CriticalClass → ZMod 8) : Prop :=
  ∀ ⦃s t : N.CriticalClass⦄ ⦃B : ℝ × N.Slice → FormSpace⦄ ⦃d : ℕ⦄, N.term.IsSolutionOn univ B →
    B ∈ N.cylinder.between (fun _ => s) (fun _ => t) → 8 * N.bundle.cylinder.charge B + c s t = d →
      (d : ZMod 8) = δ s - δ t

/-- Real numbers tend to infinity along an ultrafilter, or they are bounded. -/
private theorem tendsto_or (l : Ultrafilter ι) (f : ι → ℝ) :
    Tendsto f l atBot ∨ Tendsto f l atTop ∨ ∃ R, ∀ᶠ n in l, |f n| ≤ R := by
  by_cases h : ∃ R, ∀ᶠ n in l, |f n| ≤ R
  · exact .inr (.inr h)
  push Not at h
  rcases Ultrafilter.eventually_or.1 (.of_forall fun n => le_total (f n) 0 :
    ∀ᶠ n in l, f n ≤ 0 ∨ 0 ≤ f n) with h2 | h2
  · refine .inl (tendsto_atBot.2 fun R => ?_)
    filter_upwards [h (-R), h2] with n h1 h2
    rw [abs_of_nonpos h2] at h1
    linarith
  · refine .inr (.inl (tendsto_atTop.2 fun R => ?_))
    filter_upwards [h R, h2] with n h1 h2
    rw [abs_of_nonneg h2] at h1
    exact h1.le

variable {c : N.CriticalClass → N.CriticalClass → ℝ} (hc : N.IsGrading c)
  {δ : N.CriticalClass → ZMod 8} (hδ : N.IsDegree c δ) {A : ι → ℝ × N.Slice → FormSpace}
  {a b : ι → ℝ} {s s' : N.CriticalClass} {q : ℝ}
include hc hδ

/-- **The dimension of a chain** modulo eight. -/
theorem IsChain.natCast_eq {l : Filter ι} (h : N.IsChain l A b s' a s q) {d : ℕ}
    (hd : 8 * q + c s s' = d) : (d : ZMod 8) = δ s - δ s' := by
  induction h generalizing d with
  | calm h =>
    have h1 := hc.add s' s' s'
    obtain rfl : d = 0 := by
      rify
      linarith
    simp
  | @step a t T s u B k q h hT hB hk h' ih =>
    obtain ⟨e, he, -⟩ :=
      hc.exists_nat hB.isSolutionOn hB.exists_norm_le hB.mem_between hB.integrable
    obtain ⟨d', hd'⟩ := h'.exists_nat hc
    obtain rfl : d = e + 8 * k + d' := by
      rify
      linarith [hc.add s u s']
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self 8, zero_mul, add_zero,
      hδ hB.isSolutionOn hB.mem_between he, ih hd']
    ring

/-- **A chain at many times**.  If there are more times far from each other than the dimension of
the chain, then at one of them the connections are near a class. -/
theorem IsChain.exists_forall_isNear (h : N.IsChain l A b s' a s q) {d : ℕ}
    (hd : 8 * q + c s s' = d) {σ : Type*} {S : Finset σ} (hS : d < S.card) {r : σ → ι → ℝ}
    (ha : ∀ i ∈ S, ∀ᶠ n in l, a n ≤ r i n) (hb : ∀ i ∈ S, ∀ᶠ n in l, r i n ≤ b n)
    (hr : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Tendsto (fun n => |r i n - r j n|) l atTop) :
    ∃ i ∈ S, ∃ u, (∀ θ > 0, ∀ᶠ n in l, N.IsNear θ (timeSlice (A n) (r i n)) u) ∧
      ∃ d₁ d₂ : ℕ, d₁ + d₂ = d ∧ (d₁ : ZMod 8) = δ s - δ u ∧ (d₂ : ZMod 8) = δ u - δ s' ∧
        (d₁ = 0 → s = u) ∧ (d₂ = 0 → u = s') := by
  classical
  induction h generalizing S d with
  | calm h =>
    have h1 := hc.add s' s' s'
    obtain rfl : d = 0 := by
      rify
      linarith
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hS
    refine ⟨i, hi, s', fun θ hθ => ?_, 0, 0, rfl, by simp, by simp, fun _ => rfl, fun _ => rfl⟩
    filter_upwards [h.isNear hθ, ha i hi, hb i hi] with n hn h1 h2 using hn _ ⟨h1, h2⟩
  | @step a t T s u B k q h hT hB hk h' ih =>
    obtain ⟨e, he, he0, -⟩ :=
      hc.exists_nat hB.isSolutionOn hB.exists_norm_le hB.mem_between hB.integrable
    obtain ⟨d', hd'⟩ := h'.exists_nat hc
    have hds : d = e + 8 * k + d' := by
      rify
      linarith [hc.add s u s']
    have he1 : 1 ≤ e + 8 * k := by
      by_contra! h0
      obtain ⟨rfl, rfl⟩ : e = 0 ∧ k = 0 := by omega
      exact (hk rfl (he0 rfl).1).ne' (he0 rfl).2
    have heδ : ((e + 8 * k : ℕ) : ZMod 8) = δ s - δ u := by
      rw [← hδ hB.isSolutionOn hB.mem_between he, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_self 8, zero_mul, add_zero]
    have hd'δ : (d' : ZMod 8) = δ u - δ s' := h'.natCast_eq hc hδ hd'
    have hslice (n : ι) (x : ℝ) :
        timeSlice (A n ∘ translate N.Slice (t n)) (x - t n) = timeSlice (A n) x := by
      conv_rhs => rw [← sub_add_cancel x (t n)]
      rfl
    have htri (i : σ) := tendsto_or l fun n => r i n - t n
    -- a time before the trajectory
    by_cases h0 : ∃ i ∈ S, Tendsto (fun n => r i n - t n) l atBot
    · obtain ⟨i, hi, h1⟩ := h0
      refine ⟨i, hi, s, fun θ hθ => ?_, 0, d, zero_add d, by simp, ?_, fun _ => rfl,
        fun h0 => by omega⟩
      · obtain ⟨R, hR⟩ := hB.exists_isNear hθ
        filter_upwards [hR, h.isNear hθ, ha i hi, tendsto_atBot.1 h1 (-R)] with n hR h2 h3 h4
        rcases le_total (r i n) (t n - T n) with h5 | h5
        · exact h2 _ ⟨h3, h5⟩
        · rw [← hslice]
          exact hR.1 _ ⟨by linarith, h4⟩
      · rw [hds, Nat.cast_add, heδ, hd'δ]
        ring
    -- all but one are after it
    push Not at h0
    set S' := S.filter fun i => Tendsto (fun n => r i n - t n) l atTop
    have hS' : d' < S'.card := by
      have h1 : (S \ S').card ≤ 1 := by
        refine Finset.card_le_one.2 fun i hi j hj => by_contra fun hij => ?_
        simp only [S', Finset.mem_sdiff, Finset.mem_filter, not_and] at hi hj
        obtain ⟨R, hR⟩ := ((htri i).resolve_left (h0 i hi.1)).resolve_left (hi.2 hi.1)
        obtain ⟨R', hR'⟩ := ((htri j).resolve_left (h0 j hj.1)).resolve_left (hj.2 hj.1)
        obtain ⟨n, h1, h2, h3⟩ := (hR.and (hR'.and
          ((hr i hi.1 j hj.1 hij).eventually_gt_atTop (R + R')))).exists
        have := abs_sub_le (r i n) (t n) (r j n)
        rw [abs_sub_comm (t n)] at this
        linarith
      have h2 : (S \ S').card + S'.card = S.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S)
      omega
    have hS'S {i : σ} (hi : i ∈ S') := Finset.mem_filter.1 hi
    by_cases h1 : ∃ i ∈ S', ∀ᶠ n in l, r i n ≤ t n + T n
    · obtain ⟨i, hi, h1⟩ := h1
      refine ⟨i, (hS'S hi).1, u, fun θ hθ => ?_, e + 8 * k, d', hds.symm, heδ, hd'δ, fun h0 => ?_,
        fun h0 => ?_⟩
      · obtain ⟨R, hR⟩ := hB.exists_isNear hθ
        filter_upwards [hR, h1, tendsto_atTop.1 (hS'S hi).2 R] with n hR h1 h2
        rw [← hslice]
        exact hR.2 _ ⟨h2, by linarith⟩
      · omega
      · exact (h'.isCalmBetween hc (by rw [hd', h0, Nat.cast_zero])).1
    · push Not at h1
      obtain ⟨i, hi, w, hw, d₁, d₂, h2, h3, h4, h5, h6⟩ := ih hd' hS' (fun i hi =>
        (h1 i hi).mono fun n hn => hn.le) (fun i hi => hb i (hS'S hi).1)
          fun i hi j hj => hr i (hS'S hi).1 j (hS'S hj).1
      refine ⟨i, (hS'S hi).1, w, hw, e + 8 * k + d₁, d₂, by omega, ?_, h4, fun h0 => by omega, h6⟩
      rw [Nat.cast_add, heδ, h3]
      ring

end SliceDatum

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {k : κ}
  {c : (N k).CriticalClass → (N k).CriticalClass → ℝ} (hc : (N k).IsGrading c)
  {δ : (N k).CriticalClass → ZMod 8} (hδ : (N k).IsDegree c δ)
include hc hδ

/-- **The dimension of the trajectories lost on an end** modulo eight. -/
theorem IsBrokenAfter.natCast_eq {l : Filter ι} {A : ι → M → FormSpace} {t : ι → ℝ}
    {s s' : (N k).CriticalClass} {q : ℝ} (h : W.IsBrokenAfter l A t k s s' q) {d : ℕ}
    (hd : 8 * q + (if 0 < ε k then c s s' else c s' s) = d) :
    (d : ZMod 8) = if 0 < ε k then δ s - δ s' else δ s' - δ s := by
  obtain ⟨B, b, -, -, h⟩ := h
  split_ifs at h hd ⊢ <;> exact h.natCast_eq hc hδ hd

/-- **The trajectories lost on an end** at many times. -/
private theorem IsBrokenAfter.exists_forall_isNear {A : ι → M → FormSpace} {t : ι → ℝ}
    {s s' : (N k).CriticalClass} {q : ℝ} (h : W.IsBrokenAfter l A t k s s' q) {d : ℕ}
    (hd : 8 * q + (if 0 < ε k then c s s' else c s' s) = d) (ht : Tendsto t l atTop)
    {σ : Type*} {S : Finset σ} (hS : d < S.card) {r : σ → ι → ℝ}
    (hrt : ∀ i ∈ S, ∀ᶠ n in l, t n ≤ r i n)
    (hr : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Tendsto (fun n => |r i n - r j n|) l atTop) :
    ∃ i ∈ S, ∃ u, (∀ θ > 0, ∀ᶠ n in l,
      (N k).IsNear θ ((W.toEnd k).slice (A n) (ε k * r i n)) u) ∧ ∃ d' ≤ d,
        (d' : ZMod 8) = (if 0 < ε k then δ u - δ s' else δ s' - δ u) ∧ (d' = 0 → u = s') := by
  obtain ⟨B, b, hB, hb, h⟩ := h
  have hε (x : ℝ) : ε k * (ε k * x) = x := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  by_cases h1 : ∃ i ∈ S, ∀ᶠ n in l, b n ≤ r i n
  · obtain ⟨i, hi, h1⟩ := h1
    refine ⟨i, hi, s', fun θ hθ => ?_, 0, zero_le, by simp, fun _ => rfl⟩
    filter_upwards [hb θ hθ, h1] with n hn h1 using hn _ (h1.trans_eq (hε _).symm)
  push Not at h1
  have hslice {i : σ} (hi : i ∈ S) : ∀ᶠ n in l,
      timeSlice (B n) (ε k * r i n) = (W.toEnd k).slice (A n) (ε k * r i n) := by
    filter_upwards [hrt i hi, ht.eventually_ge_atTop 1] with n h1 h2
    exact funext fun y => PiLp.ext fun j => congrArg (fun v : FormSpace => v j.succ)
      (hB n (ε k * r i n, y) (by rw [hε]; exact h2.trans h1))
  rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h0 | h0
  · rw [if_pos (h0 ▸ one_pos)] at h hd
    simp only [h0, one_mul, if_pos one_pos] at hslice ⊢
    obtain ⟨i, hi, u, hu, d₁, d₂, hd', -, h2, -, h3⟩ := h.exists_forall_isNear hc hδ hd hS hrt
      (fun i hi => (h1 i hi).mono fun n hn => hn.le) hr
    refine ⟨i, hi, u, fun θ hθ => ?_, d₂, by omega, h2, h3⟩
    filter_upwards [hu θ hθ, hslice hi] with n hn h4 using h4 ▸ hn
  · have h2 : ¬(0 : ℝ) < -1 := by norm_num
    rw [h0, if_neg h2] at h hd
    simp only [h0, neg_one_mul, if_neg h2] at hslice ⊢
    obtain ⟨i, hi, u, hu, d₁, d₂, hd', h2, -, h3, -⟩ := h.exists_forall_isNear hc hδ hd hS
      (r := fun i n => -r i n) (fun i hi => (h1 i hi).mono fun n hn => neg_le_neg hn.le)
      (fun i hi => (hrt i hi).mono fun n hn => neg_le_neg hn) fun i hi j hj hij =>
        (hr i hi j hj hij).congr fun n => by rw [← neg_sub_neg, abs_sub_comm]
    refine ⟨i, hi, u, fun θ hθ => ?_, d₁, by omega, h2, fun h => (h3 h).symm⟩
    filter_upwards [hu θ hθ, hslice hi] with n hn h4 using h4 ▸ hn

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

/-- **A broken limit at many times**.  If there are more times far from each other than the
dimension of the trajectories lost on the end `k`, then at one of them the connections are near a
class. -/
theorem IsBrokenLimit.exists_forall_isNear {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem F.theory Λ Φ}
    {z : ι → Λ × (M → FormSpace)} {x : ∀ k, (N k).CriticalClass} {z' : Λ × (M → FormSpace)}
    {u : ∀ k, (N k).CriticalClass} {m : ℕ} {q : κ → ℝ} (h : W.IsBrokenLimit P l z x z' u m q)
    {d : ℕ} (hd : 8 * q k + (if 0 < ε k then c (u k) (x k) else c (x k) (u k)) = d)
    {σ : Type*} {S : Finset σ} (hS : d < S.card) {r : σ → ι → ℝ}
    (hrt : ∀ i ∈ S, Tendsto (r i) l atTop)
    (hr : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Tendsto (fun n => |r i n - r j n|) l atTop) :
    ∃ i ∈ S, ∃ w, (∀ θ > 0, ∀ᶠ n in l,
      (N k).IsNear θ ((W.toEnd k).slice (z n).2 (ε k * r i n)) w) ∧ ∃ d' ≤ d,
        (d' : ZMod 8) = (if 0 < ε k then δ w - δ (x k) else δ (x k) - δ w) ∧
          (d' = 0 → w = x k) := by
  obtain ⟨t, ht, h1, h2⟩ := h.exists_isLimitBefore
  have hε (x : ℝ) : ε k * (ε k * x) = x := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  by_cases h3 : ∃ i ∈ S, ∀ᶠ n in l, r i n ≤ t n
  · obtain ⟨i, hi, h3⟩ := h3
    refine ⟨i, hi, u k, fun θ hθ => ?_, d, le_rfl, (h2 k).natCast_eq hc hδ hd, fun h0 => ?_⟩
    · obtain ⟨R, hR⟩ := h1.exists_isNear hθ
      filter_upwards [hR, h3, (hrt i hi).eventually_ge_atTop R] with n hn h3 h4
      exact hn k _ (h4.trans_eq (hε _).symm) ((hε _).trans_le h3)
    · obtain ⟨B, b, -, -, h4⟩ := h2 k
      rw [h0, Nat.cast_zero] at hd
      split_ifs at h4 hd
      exacts [(h4.isCalmBetween hc hd).1, (h4.isCalmBetween hc hd).1.symm]
  push Not at h3
  exact (h2 k).exists_forall_isNear hc hδ hd ht hS (fun i hi => (h3 i hi).mono fun n hn => hn.le) hr

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
