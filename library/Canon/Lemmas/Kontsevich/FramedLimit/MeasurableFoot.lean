/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.FramedLimit.ChordFamily
import Canon.Lemmas.Kontsevich.Invariance.EdgeSmooth
import Mathlib.MeasureTheory.Function.Floor

/-!
# The feet of the chords between two knots are measurable

The point of an edge of a knot depends smoothly on the height inside the interval of heights of the
edge, and it is a constant without meaning outside.  So the feet of the chords between the edges of
two knots are measurable functions of the height.

## Main results

* `Kontsevich.FramedLimit.measurable_edgeParam`: the parameter of the point of an edge.
* `Kontsevich.FramedLimit.measurable_mixedChords_foot`: the feet of the chords.
-/

open Set

noncomputable section

namespace Kontsevich.FramedLimit

open Invariance

/-- The parameter of the point of an edge is a measurable function of the height. -/
theorem measurable_edgeParam {K : Knot3} {M : Picture} {s : Fin (M.c + 1) → ℝ}
    (hP : M.PresentsBy K s) (e : Fin M.c) : Measurable (edgeParam K s e) := by
  classical
  have h : edgeParam K s e = (Ioo (M.lo e) (M.hi e)).piecewise (edgeParam K s e)
      fun _ => Classical.choice ⟨0⟩ := by
    funext t
    by_cases ht : t ∈ Ioo (M.lo e) (M.hi e)
    · rw [piecewise_eq_of_mem _ _ _ ht]
    · rw [piecewise_eq_of_notMem _ _ _ ht]
      exact Function.invFunOn_neg fun ⟨x, hx, hxt⟩ => ht (hxt ▸ hP.alive_height hx)
  rw [h]
  exact (hP.contDiffOn_edgeParam e).continuousOn.measurable_piecewise continuousOn_const
    measurableSet_Ioo

/-- The parameter in `[0, 2π)` of the point of an edge is a measurable function of the height. -/
theorem measurable_edgePoint {K : Knot3} {M : Picture} {s : Fin (M.c + 1) → ℝ}
    (hP : M.PresentsBy K s) (e : Fin M.c) : Measurable fun t => (edgePoint K s e t).2 := by
  simp only [edgePoint, toIcoMod_eq_fract_mul]
  exact ((measurable_edgeParam hP e).div_const _).fract.mul_const _

/-- The feet of the chords between the edges of two knots are measurable functions of the height. -/
theorem measurable_mixedChords_foot {K K' : Knot3} {M M' : Picture} {s : Fin (M.c + 1) → ℝ}
    {s' : Fin (M'.c + 1) → ℝ} (hP : M.PresentsBy K s) (hP' : M'.PresentsBy K' s')
    (q : Fin M.c × Fin M'.c) (b : Bool) : Measurable ((mixedChords K K' M M' s s').foot q b) := by
  cases b
  · exact measurable_edgePoint hP q.1
  · exact measurable_edgePoint hP' q.2

end Kontsevich.FramedLimit

end
