/-
Changes of the time which stay on one side of a number.
-/
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Changes of the time

## Main results

* `FurtherProofs.Orbifold.exists_time_lt`, `FurtherProofs.Orbifold.exists_time_gt`: increasing
  functions which are translations on a half-line and stay on one side of a number.
-/

open scoped ContDiff
open Set

namespace FurtherProofs.Orbifold

variable {a b : ℝ}

/-- A change of the time which is the identity up to `a` and stays below `b`. -/
theorem exists_time_lt (hab : a < b) : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧
    (∀ t ≤ a, θ t = t) ∧ ∀ t, θ t < b := by
  have h1 (t : ℝ) : HasDerivAt (fun t => b - (b - a) / 2 * Real.exp (a + 1 - t))
      ((b - a) / 2 * Real.exp (a + 1 - t)) t := by
    have h2 := ((((hasDerivAt_id' t).const_sub (a + 1)).exp).const_mul ((b - a) / 2)).const_sub b
    rwa [mul_neg_one, mul_neg, neg_neg] at h2
  have h2 (t : ℝ) : 0 < (b - a) / 2 * Real.exp (a + 1 - t) :=
    mul_pos (by linarith) (Real.exp_pos _)
  obtain ⟨θ, hθ, hθ', h3, h4⟩ := RibbonGraphB.exists_smooth_increasing_glue contDiff_id
    (g := fun t => b - (b - a) / 2 * Real.exp (a + 1 - t)) (by fun_prop)
    (fun t => by rw [deriv_id]; exact one_pos) (fun t => (h1 t).deriv ▸ h2 t) (lt_add_one a)
    (by simp only [id, sub_self, Real.exp_zero]; linarith)
  have h5 {t : ℝ} (ht : a + 1 ≤ t) : θ t < b := by
    rw [h4 t ht]
    exact sub_lt_self b (h2 t)
  exact ⟨θ, hθ, hθ', h3, fun t => (le_total (a + 1) t).elim h5 fun ht =>
    ((strictMono_of_deriv_pos hθ').monotone ht).trans_lt (h5 le_rfl)⟩

/-- A change of the time which is a translation from `b` on and stays above a number. -/
theorem exists_time_gt (hab : a < b) (d : ℝ) : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
    (∀ t, 0 < deriv θ t) ∧ (∀ t ≥ b, θ t = t + d) ∧ ∀ t, a + d < θ t := by
  obtain ⟨θ, hθ, hθ', h1, h2⟩ := exists_time_lt (neg_lt_neg hab)
  refine ⟨fun t => d - θ (-t), by fun_prop, fun t => ?_, fun t ht => ?_, fun t => ?_⟩
  · rw [deriv_const_sub, deriv_comp_neg, neg_neg]
    exact hθ' _
  · simp only [h1 (-t) (neg_le_neg ht), sub_neg_eq_add, add_comm]
  · linarith [h2 (-t)]

end FurtherProofs.Orbifold
