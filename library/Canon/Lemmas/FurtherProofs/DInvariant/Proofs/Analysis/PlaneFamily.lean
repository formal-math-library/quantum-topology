import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Basic

/-!
# Smooth families over a plane of parameters

* `FurtherProofs.DInvariant.Knot.contDiff_ite_fst_lt`: two smooth maps on `ℝ × ℝ` that agree on a
  vertical strip glue along a vertical line inside the strip.

Everything is stated for plain maps, with no reference to links.
-/

open scoped ContDiff

namespace FurtherProofs.DInvariant.Knot

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two smooth maps of the plane that agree on the vertical strip `a < x < c` glue along the
vertical line `x = b` inside the strip. -/
theorem contDiff_ite_fst_lt {f g : ℝ × ℝ → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) (h : ∀ p : ℝ × ℝ, a < p.1 → p.1 < c → f p = g p) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => if p.1 < b then f p else g p := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.1 < c
  · refine hf.contDiffAt.congr_of_eventuallyEq ?_
    have hopen : IsOpen {q : ℝ × ℝ | q.1 < c} := isOpen_lt continuous_fst continuous_const
    filter_upwards [hopen.mem_nhds hp] with q hq
    by_cases hqb : q.1 < b
    · simp [hqb]
    · simp only [hqb, if_false]
      rw [h q (lt_of_lt_of_le hab (not_lt.1 hqb)) hq]
  · refine hg.contDiffAt.congr_of_eventuallyEq ?_
    have hopen : IsOpen {q : ℝ × ℝ | b < q.1} := isOpen_lt continuous_const continuous_fst
    have hp' : b < p.1 := lt_of_lt_of_le hbc (not_lt.1 hp)
    filter_upwards [hopen.mem_nhds hp'] with q hq
    have hqb : ¬ q.1 < b := not_lt.2 hq.le
    simp [hqb]

end FurtherProofs.DInvariant.Knot
