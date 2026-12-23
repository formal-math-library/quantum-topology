/-
Explicit chords of plane ovals, for tests and refutations.
-/
import Canon.KnotContact.Conormal
import Canon.Lemmas.KnotContact.Oval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Chords on the axes of ovals

The long axis of the ellipse and the waist of the curve `(cos t, sin t (1 + cos² t), 0)`, with
their degrees.
-/

noncomputable section

namespace KnotContact

open scoped RealInnerProductSpace
open Real

/-- The chord along the long axis of the ellipse, starting at `(2, 0, 0)`. -/
def longAxis : ReebChord ellipse where
  start := (!₂[2, 0, 0], !₂[-1, 0, 0])
  length := 4
  length_pos := by norm_num
  start_mem := ⟨0, by simp [ellipse_apply], norm_vec_eq_one (by ring),
    by rw [deriv_ellipse, inner_vec]; simp⟩
  finish_mem := ⟨π, by ext i; fin_cases i <;> simp [reebFlow, ellipse_apply] <;> norm_num,
    norm_vec_eq_one (by ring), by rw [reebFlow, deriv_ellipse, inner_vec]; simp⟩

theorem longAxis_start : longAxis.start = (!₂[2, 0, 0], !₂[-1, 0, 0]) := rfl

theorem longAxis_finish : longAxis.finish.1 = !₂[-2, 0, 0] := by
  ext i
  fin_cases i <;> simp [ReebChord.finish, longAxis, reebFlow] <;> norm_num

/-- The degree of the long axis of the ellipse is two. -/
theorem degree_longAxis : longAxis.degree = 2 := by
  have hs : longAxis.start.1 = !₂[2, 0, 0] := rfl
  have hpar : ∀ y : ℝ, (∃ t, ellipse 0 t = !₂[y, 0, 0]) →
      2 * Real.cos (parameter ellipse !₂[y, 0, 0]) = y ∧
        Real.sin (parameter ellipse !₂[y, 0, 0]) = 0 := by
    intro y hy
    have h : ellipse 0 (parameter ellipse !₂[y, 0, 0]) = !₂[y, 0, 0] := Function.invFun_eq hy
    rw [ellipse_apply] at h
    have a := congrArg (fun v : Space => v 0) h
    have b := congrArg (fun v : Space => v 1) h
    simp at a b
    exact ⟨a, b⟩
  obtain ⟨c1, s1⟩ := hpar 2 ⟨0, by simp [ellipse_apply]⟩
  obtain ⟨c2, s2⟩ := hpar (-2) ⟨Real.pi, by simp [ellipse_apply]⟩
  have hc : Real.cos (parameter ellipse !₂[2, 0, 0]) = 1 := by linarith
  have hc' : Real.cos (parameter ellipse !₂[-2, 0, 0]) = -1 := by linarith
  simp [ReebChord.degree, ReebChord.hessian, longAxis_finish, hs, deriv_ellipse,
    deriv_deriv_ellipse, hc, hc', s1, s2, inner_sub_left, inner_vec, Matrix.det_fin_two_of,
    Matrix.trace_fin_two_of, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  norm_num

/-- The curve with a waist. -/
abbrev waistKnot : SpaceKnot := ovalKnot 1 1 one_pos zero_le_one

/-- The chord across the waist. -/
def waistChord : ReebChord waistKnot where
  start := (!₂[0, -1, 0], !₂[0, 1, 0])
  length := 2
  length_pos := two_pos
  start_mem := ⟨-(π / 2), by simp [ovalKnot_apply, ovalCurve], norm_vec_eq_one (by ring),
    by rw [ovalKnot_apply, (hasDerivAt_ovalCurve 1 1 _).deriv, inner_vec]; simp⟩
  finish_mem := ⟨π / 2,
    by ext i; fin_cases i <;> simp [reebFlow, ovalKnot_apply, ovalCurve] <;> norm_num,
    norm_vec_eq_one (by ring),
    by rw [reebFlow, ovalKnot_apply, (hasDerivAt_ovalCurve 1 1 _).deriv, inner_vec]; simp⟩

/-- The degree of the waist is zero. -/
theorem degree_waistChord : waistChord.degree = 0 := by
  have hpar : ∀ y : ℝ, (∃ t, waistKnot 0 t = !₂[0, y, 0]) →
      cos (parameter waistKnot !₂[0, y, 0]) = 0 ∧ sin (parameter waistKnot !₂[0, y, 0]) = y := by
    intro y hy
    have h : waistKnot 0 (parameter waistKnot !₂[0, y, 0]) = !₂[0, y, 0] := Function.invFun_eq hy
    rw [ovalKnot_apply] at h
    have a := congrArg (fun v : Space => v 0) h
    have b := congrArg (fun v : Space => v 1) h
    simp [ovalCurve] at a b
    exact ⟨a, by simpa [a] using b⟩
  have e1 : waistChord.finish.1 = !₂[0, 1, 0] := by
    ext i
    fin_cases i <;> simp [ReebChord.finish, waistChord, reebFlow] <;> norm_num
  obtain ⟨c1, s1⟩ := hpar (-1) ⟨-(π / 2), by simp [ovalKnot_apply, ovalCurve]⟩
  obtain ⟨c2, s2⟩ := hpar 1 ⟨π / 2, by simp [ovalKnot_apply, ovalCurve]⟩
  simp [ReebChord.degree, ReebChord.hessian, e1, show waistChord.start.1 = !₂[0, -1, 0] from rfl,
    ovalKnot_apply, (hasDerivAt_ovalCurve 1 1 _).deriv, deriv_deriv_ovalCurve, c1, s1, c2, s2,
    inner_sub_left, inner_vec, Matrix.det_fin_two_of, Matrix.trace_fin_two_of,
    norm_vec_eq_one]
  norm_num

end KnotContact

end
