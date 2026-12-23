/-
Increasing functions which keep a level.
-/
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.Profiles

/-!
# Functions which keep a level

Two facts on increasing functions of the line, for cuts along a level.

## Main results

* `FurtherTheorems.GraphLikeBasis.saturate_le_one_iff`: saturation keeps the level `1`.
* `FurtherTheorems.GraphLikeBasis.exists_increasing_values`: an increasing function with the values
  `-1`, `0` and `1` in given points.
-/

open scoped ContDiff
open Set

namespace FurtherTheorems.GraphLikeBasis

open FieldTheoryResults.Orbifold.Rigidity (saturate saturate_of_le_one saturate_of_two_le)

/-- Saturation exceeds `1` from `1` on. -/
theorem saturate_le_one_iff {x : ℝ} : saturate x ≤ 1 ↔ x ≤ 1 := by
  refine ⟨fun h => ?_, fun h => (saturate_of_le_one h).trans_le h⟩
  by_contra hx
  rcases le_total 2 x with h2 | h2
  · rw [saturate_of_two_le h2] at h
    norm_num at h
  · have := mul_nonneg (Real.smoothTransition.nonneg (x - 1)) (sub_nonneg.2 h2)
    rw [saturate] at h
    linarith

/-- An increasing function which vanishes in `0` and has the values `-1` and `1` in given points
on the two sides. -/
theorem exists_increasing_values {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ φ (-a) = -1 ∧ φ 0 = 0 ∧ φ b = 1 := by
  have hd : ∀ r t : ℝ, HasDerivAt (fun t : ℝ => t / r) (1 / r) t := fun r t =>
    (hasDerivAt_id t).div_const r
  obtain ⟨φ, hφ, hφ', hl, hr⟩ := Real.exists_increasing_join (f := fun t => t / a)
    (g := fun t => t / b) (p := -(2 * a)) (a₀ := -a) (a := -a) (q := 0) (p' := -b) (b := 0)
    (b₀ := b) (q' := 2 * b) (by fun_prop)
    (fun t _ => by rw [(hd a t).deriv]; positivity) (by fun_prop)
    (fun t _ => by rw [(hd b t).deriv]; positivity) (by linarith) le_rfl (by linarith)
    (by linarith) (by linarith) hb.le (by linarith)
    (by rw [zero_div]; exact div_neg_of_neg_of_pos (neg_neg_of_pos ha) ha)
  exact ⟨φ, hφ, hφ', by rw [hl _ ⟨le_rfl, le_rfl⟩, neg_div, div_self ha.ne'],
    by rw [hr _ ⟨le_rfl, hb.le⟩, zero_div], by rw [hr _ ⟨hb.le, le_rfl⟩, div_self hb.ne']⟩

end FurtherTheorems.GraphLikeBasis
