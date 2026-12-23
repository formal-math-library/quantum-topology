/-
The arcs from the top of the circle to the points of the twist.
-/
import Canon.Lemmas.Knot.DiscStringLink.Twist
import Canon.Lemmas.LinkHomotopy.Plane.Straight

/-!
# Arcs from the point `i` of the circle

## Main results

* `DiscStringLink.isArcSystem_fromTop`: the segments from `i` to the points of the twist.
-/

open Set unitInterval LinkHomotopy.Plane

noncomputable section

namespace DiscStringLink

/-- The segments from `i` to `0` and `1 / 2` are a system of arcs. -/
theorem isArcSystem_fromTop :
    IsArcSystem (centres twistPts) Complex.I fun j => straightArc Complex.I (centres twistPts j) := by
  have hre : ∀ j (t : I), (straightArc Complex.I (centres twistPts j) t).re =
      (t : ℝ) * (centres twistPts j).re := fun j t => by simp [straightArc_apply]
  have him : ∀ j (t : I), (straightArc Complex.I (centres twistPts j) t).im = 1 - (t : ℝ) :=
    fun j t => by fin_cases j <;> simp [straightArc_apply, centres, twistPts_zero, twistPts_one] <;>
      ring
  have hp : ∀ j, 0 ≤ (centres twistPts j).re ∧ (centres twistPts j).re ≤ 1 / 2 ∧
      (centres twistPts j).im = 0 := fun j => by
    fin_cases j <;> norm_num [centres, twistPts_zero, twistPts_one]
  refine ⟨by simp, fun j => ⟨by simp [straightArc_apply], by simp [straightArc_apply]⟩,
    fun j s t e => ?_, fun j t ht => ?_, fun j l hjl s t e => ?_, fun j l t e => ?_⟩
  · have := congrArg Complex.im e
    rw [him, him] at this
    exact Subtype.ext (by linarith)
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [hre, him, abs_of_nonneg (mul_nonneg t.2.1 (hp j).1), abs_of_nonneg (by linarith [t.2.2])]
    have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h => ht (Subtype.ext h.symm)
    nlinarith [(hp j).2.1]
  · have h1 := congrArg Complex.im e
    rw [him, him] at h1
    obtain rfl : s = t := Subtype.ext (by linarith)
    have h2 := congrArg Complex.re e
    rw [hre, hre] at h2
    have : (s : ℝ) = 0 := by
      fin_cases j <;> fin_cases l <;> simp [centres, twistPts_zero, twistPts_one] at h2 hjl <;>
        simp [h2]
    exact ⟨Subtype.ext this, Subtype.ext this⟩
  · have h1 := congrArg Complex.im e
    rw [him, (hp l).2.2] at h1
    have h2 := congrArg Complex.re e
    rw [hre, show (t : ℝ) = 1 by linarith, one_mul] at h2
    exact twistPts.injective (Subtype.ext (Complex.ext h2 ((hp j).2.2.trans (hp l).2.2.symm))) |>.symm

end DiscStringLink

end
