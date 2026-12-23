/-
Segments and chains of trajectories with little energy in each window of length one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.LimitEnergies
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Quiet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CalmGauge

/-!
# Segments with little energy in each window

A segment with little energy in each window of length one has little energy altogether, and none in
the limit.  So a chain of trajectories has much energy in some window, or it is calm.

## Main definition

* `FurtherProofs.InstantonKnot.SliceDatum.IsQuietEnergy`: energies which are small enough for it.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.exists_isQuietEnergy`: there are such energies.
* `FurtherProofs.InstantonKnot.SliceDatum.IsQuietEnergy.isCalmBetween`: segments.
* `FurtherProofs.InstantonKnot.SliceDatum.IsQuietEnergy.isCalmBetween_of_isChain`: chains.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : SliceDatum J} {ε : ℝ}

variable (N ε) in
/-- Solutions with energy at most `ε` in each window of length one have little energy far from both
ends of their interval. -/
def IsQuietEnergy : Prop :=
  ∀ η > 0, ∃ r, 1 ≤ r ∧ ∀ (A : ℝ × N.Slice → FormSpace) (a b : ℝ), N.term.IsSolutionOn (Ioo a b) A →
    (∀ t, a ≤ t → t + 1 ≤ b → ∫ s in t..(t + 1), N.bundle.sliceEnergy A s ≤ ε) → a + r ≤ b - r →
      ∫ t in (a + r)..(b - r), N.bundle.sliceEnergy A t ≤ η

/-- Smaller energies. -/
theorem IsQuietEnergy.mono {ε' : ℝ} (h : N.IsQuietEnergy ε) (hε : ε' ≤ ε) : N.IsQuietEnergy ε' :=
  fun η hη => (h η hη).imp fun _ h => ⟨h.1, fun A a b hA hw =>
    h.2 A a b hA fun t ha hb => (hw t ha hb).trans hε⟩

variable [J.Boundaryless] [ConnectedSpace N.Slice] (hN : N.term.IsRegular)
include hN

/-- **The energy of a solution with little energy in each window** is near both ends of the
interval. -/
theorem exists_isQuietEnergy : ∃ ε > 0, N.IsQuietEnergy ε := by
  obtain ⟨ε, hε, δ, hδ, C, hC, r₀, h⟩ := N.term.exists_norm_sub_le_of_windows hN
  set K := N.frame.volume.real univ * C ^ 2
  have hK : 0 ≤ K := by positivity
  refine ⟨ε, hε, fun η hη => ?_⟩
  have h1 : Tendsto (fun r => K * (2 * Real.exp (-(2 * δ) * r) / (2 * δ))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun r : ℝ => -(2 * δ) * r) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (((Real.tendsto_exp_atBot.comp h2).const_mul 2).div_const (2 * δ)).const_mul K
  obtain ⟨r, ⟨hr, hr1⟩, hr0⟩ := ((h1.eventually_le_const hη).and (eventually_ge_atTop 1)).and
    (eventually_ge_atTop (r₀ / 2)) |>.exists
  refine ⟨r, hr1, fun A a b hA hw hab => le_trans ?_ hr⟩
  obtain ⟨X, -, g, -, h3⟩ := h A a b hA (by linarith) hw
  have h2 (t : ℝ) (ht : t ∈ Ioo (a + r) (b - r)) : N.bundle.sliceEnergy A t ≤
      K * Real.exp (-(2 * δ) * min (t - a) (b - t)) := by
    rw [hA.sliceEnergy_eq ⟨by linarith [ht.1], by linarith [ht.2]⟩, mul_assoc, mul_comm]
    refine (integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) (integrable_const _)
      (ae_of_all _ fun y => ?_)).trans_eq (by rw [integral_const, smul_eq_mul, mul_comm])
    refine (pow_le_pow_left₀ (norm_nonneg _) (h3 t
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ y).1 2).trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have h4 := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hab
    (hA.isConnection.continuous_sliceEnergy.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) h2
  rw [intervalIntegral.integral_const_mul] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left (integral_exp_min_le (by positivity) hab) hK)

variable (h : N.IsQuietEnergy ε) {ι : Type*} {l : Filter ι} [l.NeBot]
  {A : ι → ℝ × N.Slice → FormSpace} {a b : ι → ℝ} {s s' : N.CriticalClass}
  (hw : ∀ᶠ n in l, ∀ t, a n ≤ t → t + 1 ≤ b n →
    ∫ x in t..(t + 1), N.bundle.sliceEnergy (A n) x ≤ ε)
include h hw

/-- **Segments with little energy in each window of length one** are calm. -/
theorem IsQuietEnergy.isCalmBetween (hA : N.IsSegment l A a b s s') :
    s = s' ∧ N.IsCalmBetween l A a b s := by
  obtain ⟨e, he, hcalm⟩ := exists_isCalmBetween hN
  refine hcalm hA ?_
  have hi (n : ι) (s t : ℝ) : IntervalIntegrable (N.bundle.sliceEnergy (A n)) volume s t :=
    (hA.isConnection n).continuous_sliceEnergy.intervalIntegrable _ _
  have h0 (n : ι) (t : ℝ) : 0 ≤ N.bundle.sliceEnergy (A n) t :=
    QuaternionBundle.sliceEnergy_nonneg _ _
  obtain ⟨r, hr, h⟩ := h (e / 3) (by positivity)
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  filter_upwards [hA.isSolutionOn 0, hA.le, hw,
    (hA.left.tendsto_energy (r := 2 * r) (by positivity)).eventually_le_const
      (by positivity : 0 < e / 3),
    (hA.right.tendsto_energy hr0).eventually_le_const (by positivity : 0 < e / 3)]
    with n h2 h3 h4 h5 h6
  rw [sub_zero, add_zero] at h2
  have hmono {s t s' t' : ℝ} (h1 : s' ≤ s) (h2 : s ≤ t) (h3 : t ≤ t') :
      ∫ x in s..t, N.bundle.sliceEnergy (A n) x ≤ ∫ x in s'..t', N.bundle.sliceEnergy (A n) x :=
    intervalIntegral.integral_mono_interval h1 h2 h3 (ae_of_all _ (h0 n)) (hi n _ _)
  rcases le_total (b n) (a n + 2 * r) with h7 | h7
  · exact (hmono (by linarith) h3 h7).trans (h5.trans (by linarith))
  · have h8 := h (A n) (a n) (b n) h2 h4 (by linarith)
    have h9 := intervalIntegral.integral_add_adjacent_intervals (hi n (a n) (a n + r))
      (hi n (a n + r) (b n - r))
    have h10 := intervalIntegral.integral_add_adjacent_intervals (hi n (a n) (b n - r))
      (hi n (b n - r) (b n))
    have h11 := hmono (s := a n) (t := a n + r) (s' := a n - 2 * r) (t' := a n + 2 * r)
      (by linarith) (by linarith) (by linarith)
    have h12 := hmono (s := b n - r) (t := b n) (s' := b n - r) (t' := b n + r)
      le_rfl (by linarith) (by linarith)
    linarith

omit [J.Boundaryless] [ConnectedSpace N.Slice] [l.NeBot] hN h hw in
private theorem IsChain.eventually_le {q : ℝ} (h : N.IsChain l A b s' a s q) :
    ∀ᶠ n in l, a n ≤ b n := by
  induction h with
  | calm h => exact h.le
  | step h1 hT _ _ _ ih =>
    filter_upwards [h1.le, hT.eventually_ge_atTop 0, ih] with n h1 h2 h3
    linarith

/-- **Chains with little energy in each window of length one** are calm. -/
theorem IsQuietEnergy.isCalmBetween_of_isChain {q : ℝ} (hq : N.IsChain l A b s' a s q)
    (hA : ∀ n, N.bundle.cylinder.IsConnection (A n))
    (hs : ∀ r, ∀ᶠ n in l, N.term.IsSolutionOn (Ioo (a n - r) (b n + r)) (A n)) :
    q = 0 ∧ s = s' ∧ N.IsCalmBetween l A a b s := by
  cases hq with
  | calm h => exact ⟨rfl, rfl, h⟩
  | @step _ t T _ u B k q h1 hT hB hk h2 =>
    exfalso
    have hb := h2.eventually_le
    have h3 : N.IsSegment l A (fun n => t n - T n) (fun n => t n + T n) s u := by
      refine ⟨hA, fun r => ?_, ?_, h1.right, ?_⟩
      · filter_upwards [hs r, hb, h1.le] with n h3 h4 h5
        exact h3.mono (Ioo_subset_Ioo (by linarith) (by linarith))
      · filter_upwards [hT.eventually_ge_atTop 0] with n hn
        linarith
      · cases h2 with
        | calm h => exact h.left
        | step h _ _ _ _ => exact h.left
    obtain ⟨rfl, h4⟩ := h.isCalmBetween hN (by
      filter_upwards [hw, hb, h1.le] with n hw h4 h5 τ h6 h7
      exact hw τ (by linarith) (by linarith)) h3
    have h5 := h3.tendsto_charge (e := 0) (by simpa using h4.tendsto_energy le_rfl)
    have h6 := tendsto_nhds_unique hB.tendsto_charge (h5.congr fun n => by
      rw [(hA n).intervalCharge_comp_translate]
      ring_nf)
    rw [sub_self, add_zero, mul_zero] at h6
    have h7 := value_sub_le hB.isSolutionOn hB.mem_between hB.integrable
    rw [sub_self] at h7
    have h8 : 0 ≤ N.bundle.cylinder.charge B := nonneg_of_mul_nonneg_right h7 (by positivity)
    have h9 : (k : ℝ) = 0 := le_antisymm (by linarith) k.cast_nonneg
    exact (hk (Nat.cast_eq_zero.1 h9) rfl).ne' (by linarith)

end FurtherProofs.InstantonKnot.SliceDatum
