/-
Three points on a diameter of the disc with their arcs from the top.
-/
import Canon.Knot.DiscStringLink
import Canon.Lemmas.LinkHomotopy.Plane.Straight

/-!
# Three points in a row

Three points of the real diameter of the disc and the segments to them from `i`, a system of arcs.

## Main results

* `DiscStringLink.rowPts`: the points.
* `DiscStringLink.isArcSystem_row`: the segments from `i` are a system of arcs.
-/

open Set unitInterval LinkHomotopy
open scoped Topology

noncomputable section

namespace DiscStringLink

/-- Three points on the real diameter. -/
def rowPts : Fin 3 ↪ openDisc where
  toFun := ![⟨-(1 / 2), by simp [openDisc]; norm_num⟩, ⟨0, by simp [openDisc]⟩,
    ⟨1 / 2, by simp [openDisc]; norm_num⟩]
  inj' := by
    intro i j h
    have h' := congrArg (fun z : openDisc => (z : ℂ).re) h
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at h')

/-- The segments from `i` to three points on the real diameter are a system of arcs. -/
theorem isArcSystem_row : IsArcSystem (centres rowPts) Complex.I
    fun j => Plane.straightArc Complex.I (centres rowPts j) := by
  have hp : ∀ j, |(centres rowPts j).re| ≤ 1 / 2 ∧ (centres rowPts j).im = 0 := fun j => by
    fin_cases j <;> simp [centres, rowPts]
  have hre : ∀ j (t : I), (Plane.straightArc Complex.I (centres rowPts j) t).re =
      (t : ℝ) * (centres rowPts j).re := fun j t => by simp [Plane.straightArc_apply]
  have him : ∀ j (t : I), (Plane.straightArc Complex.I (centres rowPts j) t).im = 1 - (t : ℝ) :=
    fun j t => by simp [Plane.straightArc_apply, (hp j).2]; ring
  refine ⟨by simp, fun j => ⟨by simp [Plane.straightArc_apply], by simp [Plane.straightArc_apply]⟩,
    fun j s t e => ?_, fun j t ht => ?_, fun j l hjl s t e => ?_, fun j l t e => ?_⟩
  · have := congrArg Complex.im e
    rw [him, him] at this
    exact Subtype.ext (by linarith)
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [hre, him, abs_mul, abs_of_nonneg t.2.1, abs_of_nonneg (show 0 ≤ 1 - (t : ℝ) by linarith [t.2.2])]
    have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h => ht (Subtype.ext h.symm)
    nlinarith [(hp j).1]
  · have h1 := congrArg Complex.im e
    rw [him, him] at h1
    obtain rfl : s = t := Subtype.ext (by linarith)
    have h2 := congrArg Complex.re e
    rw [hre, hre, mul_eq_mul_left_iff] at h2
    rcases h2 with h2 | h2
    · exact absurd (rowPts.injective (Subtype.ext (Complex.ext h2 ((hp j).2.trans (hp l).2.symm)))) hjl
    · exact ⟨Subtype.ext h2, Subtype.ext h2⟩
  · have h1 := congrArg Complex.im e
    rw [him, (hp l).2] at h1
    have h2 := congrArg Complex.re e
    rw [hre, show (t : ℝ) = 1 by linarith, one_mul] at h2
    exact rowPts.injective (Subtype.ext (Complex.ext h2 ((hp j).2.trans (hp l).2.symm))) |>.symm

end DiscStringLink

end
