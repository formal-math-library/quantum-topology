/-
Instantons for small multiples of directions converge near given times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ChangedLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.EndSegments
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ExistsChain
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Grading

/-!
# Dimensions for changed perturbations

Let small multiples of directions be added to a regular perturbation of the Chern-Simons function,
and let the coefficients tend to zero.  Between two times at which they are quiet the solutions have
the dimension of a chain of trajectories of the given perturbation, which is not negative.  So near
given times instantons converge to trajectories whose dimension is not larger, up to bubbles.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.exists_isTrajectoryLimit_le`: the trajectories.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {ι κ : Type*} [Fintype κ] {R : κ → SliceTerm N.bundle}
  {c : ι → κ → ℝ} {A : ι → ℝ × N.Slice → FormSpace} {a b t : ι → ℝ} {s s' : N.CriticalClass}

open SliceTerm (combination)

variable (R c A) in
/-- Between the times `a n` and `b n` the connections `A n` solve the equations with multiples of
other terms.  Near these times they tend to the classes `s` and `s'`. -/
private structure IsChangedSegment (l : Filter ι) (a b : ι → ℝ) (s s' : N.CriticalClass) :
    Prop where
  isConnection (n : ι) : N.bundle.cylinder.IsConnection (A n)
  isSolutionOn (r : ℝ) : ∀ᶠ n in l,
    (N.term + combination R (c n)).IsSolutionOn (Ioo (a n - r) (b n + r)) (A n)
  le : ∀ᶠ n in l, a n ≤ b n
  left : N.IsCalmAt l A a s
  right : N.IsCalmAt l A b s'

variable [ConnectedSpace N.Slice] {l : Ultrafilter ι} (hN : N.term.IsRegular)
  (hR : ∀ j, N.term.IsDirection (R j)) (hc : Tendsto c l (𝓝 0))

namespace IsChangedSegment

include hN hR hc

/-- Near times far from its ends a segment converges to a trajectory. -/
private theorem exists_isTrajectoryLimit (h : IsChangedSegment R c A l a b s s')
    (hta : Tendsto (fun n => t n - a n) l atTop) (htb : Tendsto (fun n => b n - t n) l atTop)
    (hE : ∃ C, ∀ᶠ n in l, ∫ t in a n..b n, N.bundle.sliceEnergy (A n) t ≤ C) :
    ∃ T : ι → ℝ, Tendsto T l atTop ∧ ∃ s₁ u B k,
      N.IsTrajectoryLimit l (fun n => A n ∘ translate N.Slice (t n)) T s₁ u B k ∧
      IsChangedSegment R c A l a (fun n => t n - T n) s s₁ ∧
        IsChangedSegment R c A l (fun n => t n + T n) b u s' := by
  have hi (n : ι) (s t : ℝ) : IntervalIntegrable (N.bundle.sliceEnergy (A n)) volume s t :=
    (h.isConnection n).continuous_sliceEnergy.intervalIntegrable _ _
  have hρ : Tendsto (fun n => min (t n - a n) (b n - t n)) l atTop :=
    tendsto_atTop.2 fun c => ((tendsto_atTop.1 hta c).and (tendsto_atTop.1 htb c)).mono
      fun n hn => le_min hn.1 hn.2
  have h1 (n : ι) : min (t n - a n) (b n - t n) ≤ t n - a n := min_le_left _ _
  have h2 (n : ι) : min (t n - a n) (b n - t n) ≤ b n - t n := min_le_right _ _
  obtain ⟨C, hC⟩ := hE
  obtain ⟨T, hT, hTρ, s₁, u, B, k, hB, h3, h4⟩ := exists_isTrajectoryLimit_add hN hR hc hρ
    (fun n => (h.isConnection n).comp_translate (t n)) (by
      filter_upwards [h.isSolutionOn 0] with n hn
      refine (hn.comp_translate (t n)).mono fun x hx => ?_
      exact ⟨by linarith [hx.1, h1 n], by linarith [hx.2, h2 n]⟩) ⟨C, by
      filter_upwards [hC, hρ.eventually_ge_atTop 0] with n hn h3
      simp only [(h.isConnection n).sliceEnergy_comp_translate]
      rw [intervalIntegral.integral_comp_add_right]
      exact (intervalIntegral.integral_mono_interval (by linarith [h1 n]) (by linarith)
        (by linarith [h2 n]) (ae_of_all _ fun _ => QuaternionBundle.sliceEnergy_nonneg _ _)
          (hi n _ _)).trans hn⟩
  have h3 := IsCalmAt.of_translate h.isConnection h3
  have h4 := IsCalmAt.of_translate h.isConnection h4
  have h5 : ∀ᶠ n in l, 0 ≤ T n ∧ a n ≤ t n - T n ∧ t n + T n ≤ b n := by
    filter_upwards [hT.eventually_ge_atTop 0, hTρ 0] with n hn h5
    exact ⟨hn, by linarith [h1 n], by linarith [h2 n]⟩
  refine ⟨T, hT, s₁, u, B, k, hB, ⟨h.isConnection, fun r => ?_, h5.mono fun n hn => hn.2.1, h.left,
    by simpa [sub_eq_add_neg] using h3⟩, h.isConnection, fun r => ?_, h5.mono fun n hn => hn.2.2,
      h4, h.right⟩
  · filter_upwards [h.isSolutionOn r, h5] with n hn h5
    exact hn.mono (Ioo_subset_Ioo_right (by linarith))
  · filter_upwards [h.isSolutionOn r, h5] with n hn h5
    exact hn.mono (Ioo_subset_Ioo_left (by linarith))

omit hc in
/-- Segments with little energy have little charge. -/
private theorem exists_forall_tendsto_charge : ∃ ε > 0, ∀ {c : ι → κ → ℝ}, Tendsto c l (𝓝 0) →
    ∀ {a b : ι → ℝ} {s s' : N.CriticalClass}, IsChangedSegment R c A l a b s s' →
      (∀ᶠ n in l, ∫ t in a n..b n, N.bundle.sliceEnergy (A n) t ≤ ε) →
        s = s' ∧ Tendsto (fun n => N.bundle.intervalCharge (A n) (a n) (b n)) l (𝓝 0) := by
  obtain ⟨ε, hε, h⟩ := exists_isCalmBetween hN
  obtain ⟨ε', hε', h'⟩ := hN.exists_toFun_eq_zero hR
  refine ⟨min ε (ε' / 2), by positivity, fun {c} hc {a b s s'} hs hE => ?_⟩
  have hi (n : ι) (s t : ℝ) : IntervalIntegrable (N.bundle.sliceEnergy (A n)) volume s t :=
    (hs.isConnection n).continuous_sliceEnergy.intervalIntegrable _ _
  have h0 (n : ι) (t : ℝ) : 0 ≤ N.bundle.sliceEnergy (A n) t :=
    QuaternionBundle.sliceEnergy_nonneg _ _
  suffices hs' : N.IsSegment l A a b s s' by
    obtain ⟨rfl, h1⟩ := h hs' (hE.mono fun n hn => hn.trans (min_le_left _ _))
    have h2 := h1.tendsto_energy le_rfl
    simp only [sub_zero, add_zero] at h2
    exact ⟨rfl, by simpa using h1.toIsSegment.tendsto_charge h2⟩
  refine ⟨hs.isConnection, fun r => ?_, hs.le, hs.left, hs.right⟩
  have hr : 0 ≤ |r| + 1 := by positivity
  filter_upwards [hc.eventually h', hE, hs.le, hs.isSolutionOn (|r| + 1),
    (hs.left.tendsto_energy hr).eventually_le_const (by positivity : 0 < ε' / 4),
    (hs.right.tendsto_energy hr).eventually_le_const (by positivity : 0 < ε' / 4)]
    with n h' hE hab hn ha hb
  refine ⟨hs.isConnection n, fun t ht y i => ?_⟩
  have hr' := le_abs_self r
  have h2 := h' (A n) t (hn.mono (Ioo_subset_Ioo (by linarith [ht.1]) (by linarith [ht.2]))) ?_
  · rw [← SliceTerm.add_combination_toFun (c n) h2]
    exact hn.selfDualCurvature_add t ⟨by linarith [ht.1], by linarith [ht.2]⟩ y i
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    refine (intervalIntegral.integral_mono_interval (c := a n - (|r| + 1)) (d := b n + (|r| + 1))
      (by linarith [ht.1]) (by linarith) (by linarith [ht.2]) (ae_of_all _ (h0 n))
        (hi n _ _)).trans ?_
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hi n (a n - (|r| + 1)) (a n))
      (hi n (a n) (b n))
    have h4 := intervalIntegral.integral_add_adjacent_intervals (hi n (a n - (|r| + 1)) (b n))
      (hi n (b n) (b n + (|r| + 1)))
    have h5 := intervalIntegral.integral_mono_interval (c := a n - (|r| + 1))
      (a := a n - (|r| + 1)) (b := a n) (d := a n + (|r| + 1)) le_rfl (by linarith) (by linarith)
        (ae_of_all _ (h0 n)) (hi n _ _)
    have h6 := intervalIntegral.integral_mono_interval (c := b n - (|r| + 1))
      (a := b n) (b := b n + (|r| + 1)) (d := b n + (|r| + 1)) (by linarith) (by linarith) le_rfl
        (ae_of_all _ (h0 n)) (hi n _ _)
    linarith [hE.trans (min_le_right _ _)]

variable {d : N.CriticalClass → N.CriticalClass → ℝ} (hd : N.IsGrading d)
include hd

/-- Segments whose energy is at most a multiple of a small number. -/
private theorem exists_nat_of_le {ε : ℝ} (hε : 0 < ε)
    (hcalm : ∀ {a b : ι → ℝ} {s s' : N.CriticalClass}, IsChangedSegment R c A l a b s s' →
      (∀ᶠ n in l, ∫ t in a n..b n, N.bundle.sliceEnergy (A n) t ≤ ε) →
        s = s' ∧ Tendsto (fun n => N.bundle.intervalCharge (A n) (a n) (b n)) l (𝓝 0))
    (m : ℕ) (h : IsChangedSegment R c A l a b s s')
    (hE : ∀ᶠ n in l, ∫ t in a n..b n, N.bundle.sliceEnergy (A n) t ≤ m * (ε / 2)) :
    ∃ k : ℕ, Tendsto (fun n => 8 * N.bundle.intervalCharge (A n) (a n) (b n) + d s s') l (𝓝 k) := by
  have hi (n : ι) (s t : ℝ) : IntervalIntegrable (N.bundle.sliceEnergy (A n)) volume s t :=
    (h.isConnection n).continuous_sliceEnergy.intervalIntegrable _ _
  have h0 (n : ι) (t : ℝ) : 0 ≤ N.bundle.sliceEnergy (A n) t :=
    QuaternionBundle.sliceEnergy_nonneg _ _
  have hm {n : ι} {s t s' t' : ℝ} (h1 : s' ≤ s) (h2 : s ≤ t) (h3 : t ≤ t') :
      ∫ x in s..t, N.bundle.sliceEnergy (A n) x ≤ ∫ x in s'..t', N.bundle.sliceEnergy (A n) x :=
    intervalIntegral.integral_mono_interval h1 h2 h3 (ae_of_all _ (h0 n)) (hi n _ _)
  have hcalm' {a : ι → ℝ} {s : N.CriticalClass} (h : IsChangedSegment R c A l a b s s')
      (hE : ∀ᶠ n in l, ∫ t in a n..b n, N.bundle.sliceEnergy (A n) t ≤ ε) : ∃ k : ℕ,
        Tendsto (fun n => 8 * N.bundle.intervalCharge (A n) (a n) (b n) + d s s') l (𝓝 k) := by
    obtain ⟨rfl, h1⟩ := hcalm h hE
    have h2 := (h1.const_mul 8).add_const (d s s)
    have h3 : d s s = 0 := by linarith [hd.add s s s]
    exact ⟨0, by simpa [h3] using h2⟩
  induction m generalizing a s with
  | zero => exact hcalm' h (hE.mono fun n hn => hn.trans (by simpa using hε.le))
  | succ m ih =>
    by_cases hl : ∀ᶠ n in l, ∫ t in a n..b n, N.bundle.sliceEnergy (A n) t ≤ ε
    · exact hcalm' h hl
    obtain ⟨t, ht, hta, htb⟩ := exists_loud (fun n => (h.isConnection n).continuous_sliceEnergy) h0
      h.le (fun r => h.left.tendsto_energy) (fun r => h.right.tendsto_energy) (half_pos hε)
      (half_lt_self hε) ((Ultrafilter.eventually_not.2 hl).mono fun n hn => (not_le.1 hn).le)
    obtain ⟨T, hT, s₁, u, B, k, hB, h1, h2⟩ := h.exists_isTrajectoryLimit hN hR hc hta htb ⟨_, hE⟩
    have hT0 : ∀ᶠ n in l, 0 ≤ T n := hT.eventually_ge_atTop 0
    obtain ⟨hss, h3⟩ := hcalm h1 (by
      filter_upwards [ht, hT0, h1.le] with n ht hT0 h1
      exact (hm le_rfl h1 (by linarith)).trans (ht.2.le.trans (half_le_self hε.le)))
    obtain ⟨k', hk'⟩ := ih h2 (by
      filter_upwards [ht, hT0, h1.le, h2.le, hE] with n ht hT0 h1 h2 hE
      have h4 := hm (n := n) (s := t n + T n) (s' := t n) (by linarith) h2 le_rfl
      have h5 := intervalIntegral.integral_add_adjacent_intervals (hi n (a n) (t n))
        (hi n (t n) (b n))
      push_cast at hE
      linarith)
    obtain ⟨e, he, -⟩ :=
      hd.exists_nat hB.isSolutionOn hB.exists_norm_le hB.mem_between hB.integrable
    refine ⟨e + 8 * k + k', ?_⟩
    have h4 := ((h3.const_mul 8).add (hB.tendsto_charge.const_mul 8)).add hk'
    have h5 : 8 * 0 + 8 * (N.bundle.cylinder.charge B + k) + k' + d s u =
        ((e + 8 * k + k' : ℕ) : ℝ) := by
      push_cast
      linarith [congrArg (d · u) hss]
    refine h5 ▸ (h4.add_const (d s u)).congr fun n => ?_
    rw [(h.isConnection n).intervalCharge_comp_translate, neg_add_eq_sub, add_comm (T n),
      ← (h.isConnection n).intervalCharge_add (a n) (t n + T n) (b n),
      ← (h.isConnection n).intervalCharge_add (a n) (t n - T n) (t n + T n), ← hd.add s u s']
    ring

omit hc in
/-- **The dimension of a segment** is not negative. -/
private theorem exists_nat (hc : Tendsto c l (𝓝 0)) (h : IsChangedSegment R c A l a b s s')
    (hE : ∃ C, ∀ᶠ n in l, ∫ t in a n..b n, N.bundle.sliceEnergy (A n) t ≤ C) :
    ∃ k : ℕ, Tendsto (fun n => 8 * N.bundle.intervalCharge (A n) (a n) (b n) + d s s') l (𝓝 k) := by
  obtain ⟨ε, hε, hcalm⟩ := exists_forall_tendsto_charge (A := A) (l := l) hN hR
  obtain ⟨C, hC⟩ := hE
  obtain ⟨m, hm⟩ := exists_nat_ge (C / (ε / 2))
  exact exists_nat_of_le hN hR hc hd hε (fun h1 h2 => hcalm hc h1 h2) m h (hC.mono fun n hn =>
    hn.trans ((div_le_iff₀ (half_pos hε)).1 hm))

end IsChangedSegment

/-- Late times at which connections are near their limits. -/
private theorem exists_isCalmAt {A : ℕ → ℝ × N.Slice → FormSpace} {l : Filter ℕ} (hl : l ≤ atTop)
    (hN : N.term.IsRegular)
    (hA : ∀ n, N.bundle.cylinder.IsConnection (A n)) {x y : N.CriticalClass}
    (hx : ∀ n, A n ∈ N.cylinder.withLimits (limits x y))
    (hs : ∀ n k, ∃ R, (N.cylinder.toEnd k).IsSolutionAfter (A n) R) (β : ℕ → ℝ) :
    ∃ b : ℕ → ℝ, (∀ n, β n ≤ b n) ∧ N.IsCalmAt l A (fun n => -b n) x ∧
      N.IsCalmAt l A b y ∧ Tendsto (fun n => N.bundle.intervalCharge (A n) (-b n) (b n) -
        N.bundle.cylinder.charge (A n)) l (𝓝 0) := by
  have hN' (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsRegular := by
    rcases k with k | k <;> exact hN
  have (k : Fin 1 ⊕ Fin 1) :
      ConnectedSpace (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).Slice := by
    rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace N.Slice)
  have hδ (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  choose b hb h1 h2 h3 using fun n => QuaternionBundle.Ends.exists_late_time hN' (hA n) (hx n)
    (hs n) (hδ n) (n + 1) (max (β n) (n + 1))
  have hδ0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
  have hbn (n : ℕ) : (n : ℝ) + 1 ≤ b n := (le_max_right _ _).trans (hb n)
  have hE {c : ℕ → ℝ} (hc : ∀ n, c n = -(b n + 1) ∨ c n = b n + 1) {r : ℝ} (hr : 0 ≤ r) :
      Tendsto (fun n => ∫ s in (c n - r)..(c n + r), N.bundle.sliceEnergy (A n) s) l (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => intervalIntegral.integral_nonneg (by linarith)
      fun s _ => QuaternionBundle.sliceEnergy_nonneg _ s) ?_ hδ0
    filter_upwards [(tendsto_natCast_atTop_atTop.eventually_ge_atTop r).filter_mono hl] with n hn
    rw [← ENNReal.ofReal_le_ofReal_iff (hδ n).le]
    refine (ofReal_integral_le (hA n) hr (by linarith [hbn n]) (hc n)).trans
      ((lintegral_mono_set fun p hp => ?_).trans (h2 n))
    have h4 := (abs_le.1 (show |N.cylinder.time p - b n| ≤ r from hp)).1
    show b n - (n + 1) < N.cylinder.time p
    linarith
  refine ⟨fun n => b n + 1, fun n => by linarith [(le_max_left _ _).trans (hb n)],
    ⟨fun hr => hE (fun n => .inl rfl) hr, fun {δ} hδ => ?_⟩,
    ⟨fun hr => hE (fun n => .inr rfl) hr, fun {δ} hδ => ?_⟩, ?_⟩
  · filter_upwards [hδ0.eventually_le_const hδ] with n hn
    have h4 : N.IsNear _ (timeSlice (A n) (-b n + -1)) x := h1 n (.inl 0) (-b n)
      (show b n ≤ -1 * -b n by linarith)
    rw [neg_add]
    exact h4.mono hn
  · filter_upwards [hδ0.eventually_le_const hδ] with n hn
    have h4 : N.IsNear _ (timeSlice (A n) (b n + 1)) y := h1 n (.inr 0) (b n)
      (show b n ≤ 1 * b n by linarith)
    exact h4.mono hn
  · refine squeeze_zero_norm (fun n => ?_) hδ0
    rw [← mul_setIntegral_chargeDensity_eq (hA n) (by linarith [hbn n]), norm_sub_rev]
    exact h3 n

include hN hR

/-- **Instantons for small multiples of directions** with bounded energy converge near given times
to trajectories, up to bubbles.  The dimension does not become larger. -/
theorem exists_isTrajectoryLimit_le {c : ℕ → κ → ℝ} {A : ℕ → ℝ × N.Slice → FormSpace}
    {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop) (hc : Tendsto c l (𝓝 0))
    {d : N.CriticalClass → N.CriticalClass → ℝ} (hd : N.IsGrading d)
    (hA : ∀ n, (N.term + combination R (c n)).IsSolutionOn univ (A n)) {x y : N.CriticalClass}
    (hx : ∀ n, A n ∈ N.cylinder.withLimits (limits x y))
    (hs : ∀ n k, ∃ R, (N.cylinder.toEnd k).IsSolutionAfter (A n) R) {C m : ℝ}
    (hE : ∀ n a b, a ≤ b → ∫ t in a..b, N.bundle.sliceEnergy (A n) t ≤ C)
    (hm : ∀ n, 8 * N.bundle.cylinder.charge (A n) + d x y ≤ m) (t : ℕ → ℝ) :
    ∃ (T : ℕ → ℝ) (s s' : N.CriticalClass) (B : ℝ × N.Slice → FormSpace) (k : ℕ),
      Tendsto T l atTop ∧
        N.IsTrajectoryLimit l (fun n => A n ∘ translate N.Slice (t n)) T s s' B k ∧
          8 * (N.bundle.cylinder.charge B + k) + d s s' ≤ m := by
  obtain ⟨b, hb, hbx, hby, hbc⟩ := exists_isCalmAt hl hN (fun n => (hA n).isConnection) hx hs
    fun n => |t n| + n
  have hbn (n : ℕ) : (n : ℝ) ≤ t n - -b n ∧ (n : ℝ) ≤ b n - t n := by
    constructor <;> linarith [hb n, neg_abs_le (t n), le_abs_self (t n)]
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) l atTop := tendsto_natCast_atTop_atTop.mono_left hl
  have hab (n : ℕ) : -b n ≤ b n := by linarith [hb n, abs_nonneg (t n), n.cast_nonneg (α := ℝ)]
  have h : IsChangedSegment R c A l (fun n => -b n) b x y :=
    ⟨fun n => (hA n).isConnection, fun r => .of_forall fun n => (hA n).mono (subset_univ _),
      .of_forall hab, hbx, hby⟩
  obtain ⟨T, hT, s, s', B, k, hB, h1, h2⟩ := h.exists_isTrajectoryLimit hN hR hc
    (tendsto_atTop_mono (fun n => (hbn n).1) hn) (tendsto_atTop_mono (fun n => (hbn n).2) hn)
    ⟨C, .of_forall fun n => hE n _ _ (hab n)⟩
  obtain ⟨k₁, hk₁⟩ := h1.exists_nat hN hR hd hc ⟨C, h1.le.mono fun n hn => hE n _ _ hn⟩
  obtain ⟨k₂, hk₂⟩ := h2.exists_nat hN hR hd hc ⟨C, h2.le.mono fun n hn => hE n _ _ hn⟩
  refine ⟨T, s, s', B, k, hT, hB, ?_⟩
  have h3 := (hk₁.add (hB.tendsto_charge.const_mul 8)).add hk₂
  have h4 : k₁ + 8 * (N.bundle.cylinder.charge B + k) + k₂ ≤ m - d s s' := by
    refine le_of_tendsto_of_tendsto (h3.sub (hbc.const_mul 8))
      (tendsto_const_nhds (x := m - d s s')) (.of_forall fun n => ?_) |>.trans_eq' (by ring)
    have h5 := hm n
    have h6 := (hA n).isConnection.intervalCharge_add (-b n) (t n + T n) (b n)
    have h7 := (hA n).isConnection.intervalCharge_add (-b n) (t n - T n) (t n + T n)
    beta_reduce
    rw [(hA n).isConnection.intervalCharge_comp_translate, neg_add_eq_sub, add_comm (T n)]
    have h8 := hd.add x s s'
    have h9 := hd.add x s' y
    linarith
  have h5 := k₁.cast_nonneg (α := ℝ)
  have h6 := k₂.cast_nonneg (α := ℝ)
  linarith

end FurtherProofs.InstantonKnot.SliceDatum
