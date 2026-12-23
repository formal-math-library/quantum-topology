/-
Folds of the line exist.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.Lens
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Folds

A fold is the identity up to `1 / 2` and a parabola near `1`.

## Main result

* `FurtherProofs.FloerNaturality.exists_isFold`.
-/

noncomputable section

open Filter Real
open scoped ContDiff Topology

namespace FurtherProofs.FloerNaturality

/-- **Folds exist.** -/
theorem exists_isFold : ∃ a, IsFold a := by
  set χ : ℝ → ℝ := fun s => smoothTransition (8 * (s - 1) ^ 2 - 1) with hχ
  have hχs : ContDiff ℝ ∞ χ := smoothTransition.contDiff.comp (by fun_prop)
  set b : ℝ → ℝ := fun s => χ s * s + (1 - χ s) * (1 - 2 * (s - 1) ^ 2) with hb
  set a : ℝ → ℝ := fun s => χ s * (1 - |s - 1|) + (1 - χ s) * (1 - 2 * (s - 1) ^ 2) with ha
  have hab : ∀ s ≤ 1, a s = b s := fun s hs => by
    simp only [ha, hb, abs_of_nonpos (sub_nonpos.2 hs)]
    ring
  have hsq : ∀ (k : ℝ) s, HasDerivAt (fun s : ℝ => k * (s - 1) ^ 2) (2 * k * (s - 1)) s :=
    fun k s => ((((hasDerivAt_id' s).sub_const 1).pow 2).const_mul k).congr_deriv
      (by norm_num; ring)
  have ha1 : a =ᶠ[𝓝 1] fun s => 1 - 2 * (s - 1) ^ 2 := by
    filter_upwards [Ioo_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) < 5 / 4 by norm_num)] with s hs
    have h : χ s = 0 := smoothTransition.zero_of_nonpos (by nlinarith [hs.1, hs.2])
    simp [ha, h]
  refine ⟨a, contDiff_iff_contDiffAt.2 fun s => ?_, fun s hs => ?_, fun s => ?_, fun s hs => ?_, ?_,
    ?_⟩
  · rcases eq_or_ne s 1 with rfl | hs
    · exact ContDiffAt.congr_of_eventuallyEq (by fun_prop) ha1
    · have h : ContDiffAt ℝ ∞ (fun s : ℝ => |s - 1|) s :=
        (contDiffAt_abs (sub_ne_zero.2 hs)).comp (f := fun s : ℝ => s - 1) s (by fun_prop)
      exact (hχs.contDiffAt.mul (contDiffAt_const.sub h)).add
        ((contDiffAt_const.sub hχs.contDiffAt).mul (by fun_prop))
  · have h : χ s = 1 := smoothTransition.one_of_one_le (by nlinarith)
    rw [hab s (by linarith)]
    simp [hb, h]
  · have h : χ (2 - s) = χ s := by
      simp only [hχ]
      congr 1
      ring
    simp only [ha, h, show 2 - s - 1 = -(s - 1) by ring, abs_neg, neg_sq]
  · have h : a =ᶠ[𝓝 s] b := (eventually_lt_nhds hs).mono fun r hr => hab r hr.le
    have h1 : HasDerivAt χ (deriv smoothTransition (8 * (s - 1) ^ 2 - 1) * (2 * 8 * (s - 1))) s :=
      ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp s
        ((hsq 8 s).sub_const 1)
    have h2 : HasDerivAt b _ s :=
      (h1.mul (hasDerivAt_id' s)).add ((h1.const_sub 1).mul ((hsq 2 s).const_sub 1))
    rw [h.deriv_eq, h2.deriv]
    have h3 : 0 ≤ deriv smoothTransition (8 * (s - 1) ^ 2 - 1) * ((s - 1) ^ 2 * (2 * s - 1)) := by
      rcases le_or_gt (1 / 2) s with hs' | hs'
      · exact mul_nonneg smoothTransition.monotone.deriv_nonneg
          (mul_nonneg (sq_nonneg _) (by linarith))
      · have h4 : smoothTransition =ᶠ[𝓝 (8 * (s - 1) ^ 2 - 1)] fun _ => 1 :=
          (eventually_gt_nhds (by nlinarith)).mono fun r hr => smoothTransition.one_of_one_le hr.le
        rw [h4.deriv_eq, deriv_const, zero_mul]
    have h5 : 0 < χ s + (1 - χ s) * (4 * (1 - s)) := by
      rcases (smoothTransition.nonneg (8 * (s - 1) ^ 2 - 1)).eq_or_lt with h | h
      · simp only [hχ, ← h]
        linarith
      · exact add_pos_of_pos_of_nonneg h
          (mul_nonneg (sub_nonneg.2 (smoothTransition.le_one _)) (by linarith))
    simp only [hχ] at h5 ⊢
    linarith
  · rw [(ha1.deriv.trans (.of_forall fun s => ((hsq 2 s).const_sub 1).deriv)).deriv_eq]
    simp
  · rw [ha1.self_of_nhds]
    norm_num

end FurtherProofs.FloerNaturality

end
