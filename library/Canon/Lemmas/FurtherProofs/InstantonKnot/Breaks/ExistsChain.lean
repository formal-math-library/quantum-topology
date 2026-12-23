/-
Solutions on longer and longer pieces of a cylinder break into trajectories.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Loud
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.TrajectoryLimits

/-!
# Segments break into chains

A segment with bounded energy breaks into a chain of trajectories and bubbles, and its charge tends
to the sum of their charges.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.IsChain.tendsto_charge`: the charge.
* `FurtherProofs.InstantonKnot.SliceDatum.IsSegment.exists_isChain`: the chain.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {ι : Type*} {A : ι → ℝ × N.Slice → FormSpace}
  {a b : ι → ℝ} {s s' : N.CriticalClass}

/-- Families of translates which are calm. -/
theorem IsCalmAt.of_translate {l : Filter ι} {c t : ι → ℝ}
    (hA : ∀ n, N.bundle.cylinder.IsConnection (A n))
    (h : N.IsCalmAt l (fun n => A n ∘ translate N.Slice (t n)) c s) :
    N.IsCalmAt l A (fun n => t n + c n) s where
  tendsto_energy {r} hr := (h.tendsto_energy hr).congr fun n => by
    simp only [(hA n).sliceEnergy_comp_translate]
    rw [intervalIntegral.integral_comp_add_right]
    ring_nf
  isNear {δ} hδ := (h.isNear hδ).mono fun n hn => by
    rw [add_comm (t n)]
    exact hn

/-- Calm segments have no energy and no charge in the limit. -/
private theorem IsCalmBetween.tendsto_zero {l : Filter ι} (h : N.IsCalmBetween l A a b s) :
    Tendsto (fun n => ∫ t in a n..b n, N.bundle.sliceEnergy (A n) t) l (𝓝 0) ∧
      Tendsto (fun n => N.bundle.intervalCharge (A n) (a n) (b n)) l (𝓝 0) := by
  have h1 := h.tendsto_energy le_rfl
  simp only [sub_zero, add_zero] at h1
  refine ⟨h1, ?_⟩
  simpa using h.toIsSegment.tendsto_charge h1

/-- **The charge of a chain** is the sum of those of its trajectories and bubbles. -/
theorem IsChain.tendsto_charge {l : Filter ι} {q : ℝ} (h : N.IsChain l A b s' a s q) :
    Tendsto (fun n => N.bundle.intervalCharge (A n) (a n) (b n)) l (𝓝 q) := by
  induction h with
  | calm h => exact h.tendsto_zero.2
  | @step _ _ T _ _ _ _ _ h _ hB _ _ ih =>
    have h1 := (h.tendsto_zero.2.add hB.tendsto_charge).add ih
    rw [zero_add] at h1
    refine h1.congr fun n => ?_
    rw [(h.isConnection n).intervalCharge_comp_translate, neg_add_eq_sub, add_comm (T n),
      (h.isConnection n).intervalCharge_add, (h.isConnection n).intervalCharge_add]

variable {l : Ultrafilter ι}

/-- The first trajectory on a segment with energy. -/
private theorem exists_first [ConnectedSpace N.Slice] (hN : N.term.IsRegular) {θ θ' : ℝ}
    (hθ : 0 < θ) (hθ' : θ < θ') (h : N.IsSegment l A a b s s')
    (hl : ∀ᶠ n in l, θ' ≤ ∫ t in a n..b n, N.bundle.sliceEnergy (A n) t)
    (hE : ∃ C, ∀ᶠ n in l, ∫ t in a n..b n, N.bundle.sliceEnergy (A n) t ≤ C) :
    ∃ t T : ι → ℝ, Tendsto T l atTop ∧ (∀ᶠ n in l, ∫ x in a n..t n,
        N.bundle.sliceEnergy (A n) x = θ) ∧ ∃ s₁ u B k,
      N.IsTrajectoryLimit l (fun n => A n ∘ translate N.Slice (t n)) T s₁ u B k ∧
      N.IsSegment l A a (fun n => t n - T n) s s₁ ∧
        N.IsSegment l A (fun n => t n + T n) b u s' := by
  have hi (n : ι) (s t : ℝ) : IntervalIntegrable (N.bundle.sliceEnergy (A n)) volume s t :=
    (h.isConnection n).continuous_sliceEnergy.intervalIntegrable _ _
  have h0 (n : ι) (t : ℝ) : 0 ≤ N.bundle.sliceEnergy (A n) t :=
    QuaternionBundle.sliceEnergy_nonneg _ _
  obtain ⟨t, ht, hta, htb⟩ := exists_loud (fun n => (h.isConnection n).continuous_sliceEnergy) h0
    h.le (fun r => h.left.tendsto_energy) (fun r => h.right.tendsto_energy) hθ hθ' hl
  have hρ : Tendsto (fun n => min (t n - a n) (b n - t n)) l atTop :=
    tendsto_atTop.2 fun c => ((tendsto_atTop.1 hta c).and (tendsto_atTop.1 htb c)).mono
      fun n hn => le_min hn.1 hn.2
  obtain ⟨C, hC⟩ := hE
  have hc (n : ι) := (h.isConnection n).comp_translate (t n)
  have hs : ∀ᶠ n in l, N.term.IsSolutionOn (Ioo (-min (t n - a n) (b n - t n))
      (min (t n - a n) (b n - t n))) (A n ∘ translate N.Slice (t n)) := by
    filter_upwards [h.isSolutionOn 0] with n hn
    refine (hn.comp_translate (t n)).mono fun x hx => ?_
    have h1 := min_le_left (t n - a n) (b n - t n)
    have h2 := min_le_right (t n - a n) (b n - t n)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨T, hT, hTρ, s₁, u, B, k, hB, h1, h2⟩ := exists_isTrajectoryLimit hN hρ hc hs
    ⟨C, by
      filter_upwards [hC, ht] with n hn htn
      simp only [(h.isConnection n).sliceEnergy_comp_translate]
      rw [intervalIntegral.integral_comp_add_right]
      have h1 := min_le_left (t n - a n) (b n - t n)
      have h2 := min_le_right (t n - a n) (b n - t n)
      have h3 : 0 ≤ min (t n - a n) (b n - t n) :=
        le_min (sub_nonneg.2 htn.1.1) (sub_nonneg.2 htn.1.2)
      exact (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
        (ae_of_all _ (h0 n)) (hi n _ _)).trans hn⟩
  have h1 := IsCalmAt.of_translate h.isConnection h1
  have h2 := IsCalmAt.of_translate h.isConnection h2
  have h3 (r : ℝ) : ∀ᶠ n in l, a n + r ≤ t n - T n ∧ t n + T n ≤ b n - r :=
    (hTρ r).mono fun n hn => ⟨by linarith [hn.trans (min_le_left _ _)],
      by linarith [hn.trans (min_le_right _ _)]⟩
  have h4 : ∀ᶠ n in l, 0 ≤ T n := hT.eventually_ge_atTop 0
  refine ⟨t, T, hT, ht.mono fun n hn => hn.2, s₁, u, B, k, hB, ?_, ?_⟩
  · refine ⟨h.isConnection, fun r => ?_, (h3 0).mono fun n hn => by linarith [hn.1], h.left,
      by simpa [sub_eq_add_neg] using h1⟩
    filter_upwards [h.isSolutionOn r, h3 0, h4] with n hn h3 h4
    exact hn.mono (Ioo_subset_Ioo_right (by linarith))
  · refine ⟨h.isConnection, fun r => ?_, (h3 0).mono fun n hn => by linarith [hn.2], h2, h.right⟩
    filter_upwards [h.isSolutionOn r, h3 0, h4] with n hn h3 h4
    exact hn.mono (Ioo_subset_Ioo_left (by linarith))

/-- Segments whose energy is at most a multiple of a small number. -/
private theorem exists_isChain_of_le [ConnectedSpace N.Slice] (hN : N.term.IsRegular) {ε : ℝ}
    (hε : 0 < ε) (hcalm : ∀ {a b : ι → ℝ} {s s' : N.CriticalClass}, N.IsSegment l A a b s s' →
      (∀ᶠ n in l, ∫ t in a n..b n, N.bundle.sliceEnergy (A n) t ≤ ε) →
        s = s' ∧ N.IsCalmBetween l A a b s) (m : ℕ) (h : N.IsSegment l A a b s s')
    (hE : ∀ᶠ n in l, ∫ t in a n..b n, N.bundle.sliceEnergy (A n) t ≤ m * (ε / 2)) :
    ∃ q, N.IsChain l A b s' a s q := by
  have hi (n : ι) (s t : ℝ) : IntervalIntegrable (N.bundle.sliceEnergy (A n)) volume s t :=
    (h.isConnection n).continuous_sliceEnergy.intervalIntegrable _ _
  have h0 (n : ι) (t : ℝ) : 0 ≤ N.bundle.sliceEnergy (A n) t :=
    QuaternionBundle.sliceEnergy_nonneg _ _
  have hm {n : ι} {s t s' t' : ℝ} (h1 : s' ≤ s) (h2 : s ≤ t) (h3 : t ≤ t') :
      ∫ x in s..t, N.bundle.sliceEnergy (A n) x ≤ ∫ x in s'..t', N.bundle.sliceEnergy (A n) x :=
    intervalIntegral.integral_mono_interval h1 h2 h3 (ae_of_all _ (h0 n)) (hi n _ _)
  induction m generalizing a s with
  | zero =>
    obtain ⟨rfl, h1⟩ := hcalm h (hE.mono fun n hn => hn.trans (by simpa using hε.le))
    exact ⟨0, .calm h1⟩
  | succ m ih =>
    by_cases hl : ∀ᶠ n in l, ∫ t in a n..b n, N.bundle.sliceEnergy (A n) t ≤ ε
    · obtain ⟨rfl, h1⟩ := hcalm h hl
      exact ⟨0, .calm h1⟩
    obtain ⟨t, T, hT, ht, s₁, u, B, k, hB, h1, h2⟩ := exists_first hN (half_pos hε)
      (half_lt_self hε) h ((Ultrafilter.eventually_not.2 hl).mono fun n hn => (not_le.1 hn).le)
      ⟨_, hE⟩
    have hT0 : ∀ᶠ n in l, 0 ≤ T n := hT.eventually_ge_atTop 0
    obtain ⟨rfl, h3⟩ := hcalm h1 (by
      filter_upwards [ht, hT0, h1.le] with n ht hT0 h1
      exact (hm le_rfl h1 (by linarith)).trans (ht.le.trans (half_le_self hε.le)))
    obtain ⟨q, hq⟩ := ih h2 (by
      filter_upwards [ht, hT0, h1.le, h2.le, hE] with n ht hT0 h1 h2 hE
      have h4 := hm (n := n) (s := t n + T n) (s' := t n) (by linarith) h2 le_rfl
      have h5 := intervalIntegral.integral_add_adjacent_intervals (hi n (a n) (t n))
        (hi n (t n) (b n))
      push_cast at hE
      linarith)
    refine ⟨_, .step h3 hT hB (fun hk hu => ?_) hq⟩
    subst hk hu
    have h4 : N.IsSegment l A (fun n => t n - T n) (fun n => t n + T n) s s := by
      refine ⟨h.isConnection, fun r => ?_, hT0.mono fun n hn => by linarith, h1.right, h2.left⟩
      filter_upwards [h.isSolutionOn r, h1.le, h2.le] with n hn h1 h2
      exact hn.mono (Ioo_subset_Ioo (by linarith) (by linarith))
    obtain ⟨e, -, he⟩ := (isCompact_Icc (a := (0 : ℝ))
      (b := (m + 1 : ℕ) * (ε / 2))).ultrafilter_le_nhds (l.map fun n =>
        ∫ x in (t n - T n)..(t n + T n), N.bundle.sliceEnergy (A n) x) (by
      refine tendsto_principal.2 ?_
      filter_upwards [hE, hT0, h1.le, h2.le] with n hE hT0 h1 h2
      exact ⟨intervalIntegral.integral_nonneg (by linarith) fun x _ => h0 n x,
        (hm h1 (by linarith) h2).trans hE⟩)
    have he' : ε / 2 ≤ e := by
      have h5 := h3.tendsto_zero.1.add he
      rw [zero_add] at h5
      refine ge_of_tendsto h5 ?_
      filter_upwards [ht, hT0, h1.le] with n ht hT0 h1
      rw [intervalIntegral.integral_add_adjacent_intervals (hi n _ _) (hi n _ _), ← ht]
      exact hm le_rfl (by linarith) (by linarith)
    have h5 := hB.tendsto_charge
    simp only [(h.isConnection _).intervalCharge_comp_translate, neg_add_eq_sub,
      add_comm (T _), Nat.cast_zero, add_zero] at h5
    rw [tendsto_nhds_unique h5 (h4.tendsto_charge he)]
    simp only [sub_self, add_zero]
    have := (half_pos hε).trans_le he'
    positivity

/-- **Segments with bounded energy** break into chains of trajectories. -/
theorem IsSegment.exists_isChain [ConnectedSpace N.Slice] (hN : N.term.IsRegular)
    (h : N.IsSegment l A a b s s')
    (hE : ∃ C, ∀ᶠ n in l, ∫ t in a n..b n, N.bundle.sliceEnergy (A n) t ≤ C) :
    ∃ q, N.IsChain l A b s' a s q ∧
      Tendsto (fun n => N.bundle.intervalCharge (A n) (a n) (b n)) l (𝓝 q) := by
  obtain ⟨ε, hε, hcalm⟩ := exists_isCalmBetween hN
  obtain ⟨C, hC⟩ := hE
  obtain ⟨m, hm⟩ := exists_nat_ge (C / (ε / 2))
  exact (exists_isChain_of_le hN hε (fun h1 h2 => hcalm h1 h2) m h (hC.mono fun n hn =>
    hn.trans ((div_le_iff₀ (half_pos hε)).1 hm))).imp fun q hq => ⟨hq, hq.tendsto_charge⟩

end FurtherProofs.InstantonKnot.SliceDatum
