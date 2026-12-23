/-
Segments near given times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ExistsChain

/-!
# Segments near given times

A segment with bounded energy is considered near given times, far from both of its ends.  There it
converges to a trajectory, up to bubbles, and before and after it breaks into chains.  The charges
add up.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.IsSegment.exists_trajectory`: the trajectory.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {ι : Type*} {A : ι → ℝ × N.Slice → FormSpace}
  {a b t : ι → ℝ} {s s' : N.CriticalClass}

variable {l : Ultrafilter ι}

/-- **A segment near given times** far from its ends converges to a trajectory, up to bubbles. -/
theorem IsSegment.exists_trajectory [ConnectedSpace N.Slice] (hN : N.term.IsRegular)
    (h : N.IsSegment l A a b s s') (hta : Tendsto (fun n => t n - a n) l atTop)
    (htb : Tendsto (fun n => b n - t n) l atTop)
    (hE : ∃ C, ∀ᶠ n in l, ∫ t in a n..b n, N.bundle.sliceEnergy (A n) t ≤ C) :
    ∃ (T : ι → ℝ) (s₁ u : N.CriticalClass) (B : ℝ × N.Slice → FormSpace) (k : ℕ) (q q' : ℝ),
      Tendsto T l atTop ∧
      N.IsTrajectoryLimit l (fun n => A n ∘ translate N.Slice (t n)) T s₁ u B k ∧
      N.IsChain l A (fun n => t n - T n) s₁ a s q ∧ N.IsChain l A b s' (fun n => t n + T n) u q' ∧
      Tendsto (fun n => N.bundle.intervalCharge (A n) (a n) (b n)) l
        (𝓝 (q + (N.bundle.cylinder.charge B + k) + q')) := by
  have hi (n : ι) (s t : ℝ) : IntervalIntegrable (N.bundle.sliceEnergy (A n)) volume s t :=
    (h.isConnection n).continuous_sliceEnergy.intervalIntegrable _ _
  have h0 (n : ι) (t : ℝ) : 0 ≤ N.bundle.sliceEnergy (A n) t :=
    QuaternionBundle.sliceEnergy_nonneg _ _
  have hm {n : ι} {s t s' t' : ℝ} (h1 : s' ≤ s) (h2 : s ≤ t) (h3 : t ≤ t') :
      ∫ x in s..t, N.bundle.sliceEnergy (A n) x ≤ ∫ x in s'..t', N.bundle.sliceEnergy (A n) x :=
    intervalIntegral.integral_mono_interval h1 h2 h3 (ae_of_all _ (h0 n)) (hi n _ _)
  have hρ : Tendsto (fun n => min (t n - a n) (b n - t n)) l atTop :=
    tendsto_atTop.2 fun c => ((tendsto_atTop.1 hta c).and (tendsto_atTop.1 htb c)).mono
      fun n hn => le_min hn.1 hn.2
  have h1 (n : ι) : min (t n - a n) (b n - t n) ≤ t n - a n := min_le_left _ _
  have h2 (n : ι) : min (t n - a n) (b n - t n) ≤ b n - t n := min_le_right _ _
  obtain ⟨C, hC⟩ := hE
  obtain ⟨T, hT, hTρ, s₁, u, B, k, hB, h3, h4⟩ := exists_isTrajectoryLimit hN hρ
    (fun n => (h.isConnection n).comp_translate (t n)) (by
      filter_upwards [h.isSolutionOn 0] with n hn
      refine (hn.comp_translate (t n)).mono fun x hx => ?_
      exact ⟨by linarith [hx.1, h1 n], by linarith [hx.2, h2 n]⟩) ⟨C, by
      filter_upwards [hC, hρ.eventually_ge_atTop 0] with n hn h3
      simp only [(h.isConnection n).sliceEnergy_comp_translate]
      rw [intervalIntegral.integral_comp_add_right]
      exact (hm (by linarith [h1 n]) (by linarith) (by linarith [h2 n])).trans hn⟩
  have h3 := IsCalmAt.of_translate h.isConnection h3
  have h4 := IsCalmAt.of_translate h.isConnection h4
  have h5 : ∀ᶠ n in l, 0 ≤ T n ∧ a n ≤ t n - T n ∧ t n + T n ≤ b n := by
    filter_upwards [hT.eventually_ge_atTop 0, hTρ 0] with n hn h5
    exact ⟨hn, by linarith [h1 n], by linarith [h2 n]⟩
  obtain ⟨q, hq, hqt⟩ := IsSegment.exists_isChain (l := l) (A := A) (a := a)
    (b := fun n => t n - T n) (s := s) (s' := s₁) hN ⟨h.isConnection, fun r => by
      filter_upwards [h.isSolutionOn r, h5] with n hn h5
      exact hn.mono (Ioo_subset_Ioo_right (by linarith)), h5.mono fun n hn => hn.2.1, h.left,
        by simpa [sub_eq_add_neg] using h3⟩ ⟨C, by
      filter_upwards [hC, h5] with n hn h5
      exact (hm le_rfl h5.2.1 (by linarith)).trans hn⟩
  obtain ⟨q', hq', hqt'⟩ := IsSegment.exists_isChain (l := l) (A := A) (a := fun n => t n + T n)
    (b := b) (s := u) (s' := s') hN ⟨h.isConnection, fun r => by
      filter_upwards [h.isSolutionOn r, h5] with n hn h5
      exact hn.mono (Ioo_subset_Ioo_left (by linarith)), h5.mono fun n hn => hn.2.2, h4,
        h.right⟩ ⟨C, by
      filter_upwards [hC, h5] with n hn h5
      exact (hm (by linarith) h5.2.2 le_rfl).trans hn⟩
  refine ⟨T, s₁, u, B, k, q, q', hT, hB, hq, hq', ((hqt.add hB.tendsto_charge).add hqt').congr
    fun n => ?_⟩
  rw [(h.isConnection n).intervalCharge_comp_translate, neg_add_eq_sub, add_comm (T n),
    (h.isConnection n).intervalCharge_add, (h.isConnection n).intervalCharge_add]

end FurtherProofs.InstantonKnot.SliceDatum
