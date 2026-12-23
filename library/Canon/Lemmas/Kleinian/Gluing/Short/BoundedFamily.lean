/-
Locally bounded sequences of holomorphic functions on the unit disc.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.BoundedLimit
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Locally bounded families on the disc

A sequence of holomorphic functions on the unit disc, bounded on each smaller closed disc, has a
subsequence converging locally uniformly: its limit along an ultrafilter is uniform on each smaller
disc, so it is reached on a growing sequence of discs by one subsequence.

## Main results

* `Kleinian.Gluing.exists_subseq_tendsto_of_bounded`: the subsequence.
-/

open Complex Metric Set Filter Topology

noncomputable section

namespace Kleinian.Gluing

/-- **Montel's theorem on the unit disc**, for functions bounded on each smaller closed disc. -/
theorem exists_subseq_tendsto_of_bounded (ψ : ℕ → ℂ → ℂ) (C : ℝ → ℝ)
    (hψ : ∀ n, DifferentiableOn ℂ (ψ n) (ball 0 1))
    (hC : ∀ r < 1, ∀ n, ∀ u ∈ closedBall (0 : ℂ) r, ‖ψ n u‖ ≤ C r) :
    ∃ (Φ : ℂ → ℂ) (ns : ℕ → ℕ), StrictMono ns ∧ DifferentiableOn ℂ Φ (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun n => ψ (ns n)) Φ atTop (ball 0 1) := by
  set u : Ultrafilter ℕ := hyperfilter ℕ
  set r : ℕ → ℝ := fun n => 1 - 1 / (n + 2)
  have hr : ∀ n, 0 < r n ∧ r n < 1 := fun n => by
    have hn : (0 : ℝ) < n + 2 := by positivity
    have h1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hn]; linarith
    exact ⟨by simp only [r]; linarith, by simp only [r]; linarith [one_div_pos.2 hn]⟩
  have hrmono : Monotone r := fun a b hab => by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    simp only [r]
    gcongr
  have hlim := fun n => StableMappingClass.Moduli.exists_limit_of_bounded u (G := ψ) (c := 0)
    (R := r n) (M := C (r n))
    (.of_forall fun a => ⟨(hψ a).mono (ball_subset_ball (hr n).2.le),
      fun w hw => hC _ (hr n).2 a w (ball_subset_closedBall hw)⟩)
  choose H hHd hH using hlim
  have hid : ∀ ρ, TendstoUniformlyOn (fun (_ : ℕ) (z : ℂ) => z) id (u : Filter ℕ)
      (closedBall 0 ρ) := fun ρ =>
    Metric.tendstoUniformlyOn_iff.2 fun ε hε => .of_forall fun a z _ => by simpa using hε
  set Φ : ℂ → ℂ := fun z => limUnder (u : Filter ℕ) fun a => ψ a z
  have hunif : ∀ n, TendstoUniformlyOn ψ Φ (u : Filter ℕ) (closedBall 0 (r n)) := by
    intro n
    obtain ⟨m, hm⟩ : ∃ m, r n < r m := by
      refine ⟨n + 1, ?_⟩
      simp only [r]
      push_cast
      gcongr
      linarith
    have h := hH m (r n) hm (fun _ z => z) (hid (r n))
    exact h.congr_right fun z hz => (h.tendsto_at hz).limUnder_eq.symm
  have hu : (u : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hev : ∀ n : ℕ, ∃ᶠ a in atTop, ∀ z ∈ closedBall (0 : ℂ) (r n),
      dist (Φ z) (ψ a z) < 1 / (n + 1 : ℝ) := fun n =>
    ((Metric.tendstoUniformlyOn_iff.1 (hunif n) _ Nat.one_div_pos_of_nat).frequently).filter_mono hu
  obtain ⟨ns, hns, hclose⟩ := extraction_forall_of_frequently hev
  have hloc : TendstoLocallyUniformlyOn (fun n => ψ (ns n)) Φ atTop (ball 0 1) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    have hx' : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - ‖x‖))
    have hk' : ‖x‖ < r k := by
      simp only [r]
      have h1 : 1 / ((k : ℝ) + 2) < 1 - ‖x‖ := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by linarith)] at hk
        nlinarith
      linarith
    refine ⟨closedBall 0 (r k), mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds_of_mem
      (mem_ball_zero_iff.2 hk')), ?_⟩
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε),
      eventually_ge_atTop k] with n hn hkn z hz
    exact (hclose n z (closedBall_subset_closedBall (hrmono hkn) hz)).trans hn
  exact ⟨Φ, ns, hns, hloc.differentiableOn (.of_forall fun n => hψ (ns n)) isOpen_ball, hloc⟩

end Kleinian.Gluing

end
