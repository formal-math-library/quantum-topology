/-
Smooth periodic functions changed on an interval.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Changing a periodic function on an interval

A smooth periodic function can be replaced on an interval not wider than a period by a function
that agrees with it near the ends.

## Main results

* `FurtherProofs.BorderedGlue.exists_periodic_update`: the changed function.
-/

open scoped ContDiff Topology Real
open Set Filter Function

noncomputable section

namespace FurtherProofs.BorderedGlue

/-- The translates of a compact interval by the multiples of a turn are a closed set. -/
theorem isClosed_translates (l h : ℝ) : IsClosed {u : ℝ | ∃ k : ℤ, u + k * (2 * π) ∈ Icc l h} := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have h1 : IsClosed ((fun u : ℝ => (u : AddCircle (2 * π))) ⁻¹'
      ((fun u : ℝ => (u : AddCircle (2 * π))) '' Icc l h)) :=
    ((isCompact_Icc.image (AddCircle.continuous_mk' (2 * π))).isClosed).preimage
      (AddCircle.continuous_mk' (2 * π))
  convert h1 using 1
  ext u
  have key : ∀ v : ℝ, (v : AddCircle (2 * π)) = u ↔ ∃ k : ℤ, u + k * (2 * π) = v := fun v => by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    simp only [zsmul_eq_mul]
    exact exists_congr fun k => ⟨fun h => by linarith, fun h => by linarith⟩
  exact ⟨fun ⟨k, hk⟩ => ⟨_, hk, (key _).2 ⟨k, rfl⟩⟩, fun ⟨v, hv, he⟩ =>
    let ⟨k, hk⟩ := (key v).1 he
    ⟨k, hk ▸ hv⟩⟩

/-- **A periodic function changed on an interval.** -/
theorem exists_periodic_update {f f₀ : ℝ → ℝ} {lo hi l h : ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f (2 * π)) (hw : hi - lo ≤ 2 * π) (hf₀ : ContDiffOn ℝ ∞ f₀ (Ioo lo hi))
    (hl : lo < l) (hh : h < hi) (he : ∀ u ∈ Ioo lo hi, u ∉ Icc l h → f₀ u = f u) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Periodic g (2 * π) ∧ (∀ u ∈ Ioo lo hi, g u = f₀ u) ∧
      ∀ u, (∀ k : ℤ, u + k * (2 * π) ∉ Icc l h) → g u = f u := by
  classical
  have huniq : ∀ {u : ℝ} {k m : ℤ}, u + k * (2 * π) ∈ Ioo lo hi → u + m * (2 * π) ∈ Ioo lo hi →
      k = m := fun {u k m} hk hm => by
    have h1 : |((k - m : ℤ) : ℝ)| < 1 := by
      have h2 : |((k - m : ℤ) : ℝ)| * (2 * π) < 1 * (2 * π) := by
        rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos, abs_lt]
        push_cast
        constructor <;> linarith [hk.1, hk.2, hm.1, hm.2]
      exact lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
    have h3 : |k - m| < 1 := by exact_mod_cast h1
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h3)
  set g : ℝ → ℝ := fun u =>
    if h' : ∃ k : ℤ, u + k * (2 * π) ∈ Ioo lo hi then f₀ (u + h'.choose * (2 * π)) else f u with hg
  have hin : ∀ {u : ℝ} {k : ℤ}, u + k * (2 * π) ∈ Ioo lo hi → g u = f₀ (u + k * (2 * π)) :=
    fun {u k} hk => by
      have h' : ∃ k : ℤ, u + k * (2 * π) ∈ Ioo lo hi := ⟨k, hk⟩
      simp only [hg]
      rw [dif_pos h', huniq h'.choose_spec hk]
  have hout : ∀ u, (∀ k : ℤ, u + k * (2 * π) ∉ Icc l h) → g u = f u := fun u hu => by
    by_cases h' : ∃ k : ℤ, u + k * (2 * π) ∈ Ioo lo hi
    · obtain ⟨k, hk⟩ := h'
      rw [hin hk, he _ hk (hu k)]
      exact hp.int_mul k u
    · exact dif_neg h'
  refine ⟨g, contDiff_iff_contDiffAt.2 fun u => ?_, fun u => ?_, fun u hu => ?_, hout⟩
  · by_cases h' : ∃ k : ℤ, u + k * (2 * π) ∈ Ioo lo hi
    · obtain ⟨k, hk⟩ := h'
      have h1 : ContDiffAt ℝ ∞ (fun v => f₀ (v + k * (2 * π))) u :=
        (hf₀.contDiffAt (isOpen_Ioo.mem_nhds hk)).comp u (contDiffAt_id.add contDiffAt_const)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds hk)] with v hv
      exact hin hv
    · refine hf.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_translates l h).isOpen_compl.mem_nhds fun ⟨k, hk⟩ =>
        h' ⟨k, hl.trans_le hk.1, hk.2.trans_lt hh⟩] with v hv
      exact hout v fun k hk => hv ⟨k, hk⟩
  · by_cases h' : ∃ k : ℤ, u + k * (2 * π) ∈ Ioo lo hi
    · obtain ⟨k, hk⟩ := h'
      have e : u + 2 * π + (k - 1 : ℤ) * (2 * π) = u + k * (2 * π) := by push_cast; ring
      rw [hin hk, hin (e.symm ▸ hk), e]
    · rw [hout u fun k hk => h' ⟨k, hl.trans_le hk.1, hk.2.trans_lt hh⟩,
        hout (u + 2 * π) fun k hk => h' ⟨k + 1, ?_⟩, hp u]
      have e : u + (k + 1 : ℤ) * (2 * π) = u + 2 * π + k * (2 * π) := by push_cast; ring
      rw [e]
      exact ⟨hl.trans_le hk.1, hk.2.trans_lt hh⟩
  · have h0 : u + (0 : ℤ) * (2 * π) = u := by simp
    rw [hin (k := 0) (h0.symm ▸ hu), h0]

end FurtherProofs.BorderedGlue

end
