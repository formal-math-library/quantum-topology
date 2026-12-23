/-
A knot that meets a line at right angles in four points, with chords between them.
-/
import Canon.KnotContact.Conormal
import Canon.Lemmas.KnotContact.Oval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A knot with four collinear points

`KnotContact.RigidDiscs.collinearKnot` passes through `(12, 0, 0)`, `(2, 0, 0)`, the origin and
`(-2, 0, 0)`, each time orthogonally to the first axis.  So a chord between two of these points is
made up of shorter ones, if there are others between them.

## Main definitions

* `KnotContact.RigidDiscs.collinearKnot`: the knot.
* `KnotContact.RigidDiscs.wholeChord`: the chord between the last three points, of degree two.
* `KnotContact.RigidDiscs.nearChord`, `KnotContact.RigidDiscs.farChord`: its two halves, of the
  degrees zero and one.
* `KnotContact.RigidDiscs.outerChord`, `KnotContact.RigidDiscs.fullChord`: the chords from the first
  point to the second and to the last.
-/

noncomputable section

namespace KnotContact.RigidDiscs

open scoped RealInnerProductSpace ContDiff Manifold
open Real

/-- The curve `(2 cos³ t - 6 sin³ t (1 - sin t), sin 2t (1 + cos t), sin 2t (1 - cos t))`. -/
def collinearCurve (t : ℝ) : Space :=
  !₂[2 * cos t ^ 3 - 6 * sin t ^ 3 * (1 - sin t), 2 * sin t * cos t * (1 + cos t),
    2 * sin t * cos t * (1 - cos t)]

theorem hasDerivAt_collinearCurve (t : ℝ) : HasDerivAt collinearCurve
    !₂[-6 * cos t ^ 2 * sin t - 18 * sin t ^ 2 * cos t + 24 * sin t ^ 3 * cos t,
      2 * (cos t ^ 2 - sin t ^ 2) * (1 + cos t) - 2 * sin t ^ 2 * cos t,
      2 * (cos t ^ 2 - sin t ^ 2) * (1 - cos t) + 2 * sin t ^ 2 * cos t] t := by
  have hs := hasDerivAt_sin t
  have hc := hasDerivAt_cos t
  have hsc := (hs.const_mul 2).mul hc
  refine hasDerivAt_vec ((((hc.pow 3).const_mul 2).sub
    (((hs.pow 3).const_mul 6).mul (hs.const_sub 1))).congr_deriv ?_)
    ((hsc.mul (hc.const_add 1)).congr_deriv ?_) ((hsc.mul (hc.const_sub 1)).congr_deriv ?_) <;>
  · simp
    ring

theorem deriv_deriv_collinearCurve (t : ℝ) : ∃ a b : ℝ, deriv (deriv collinearCurve) t =
    !₂[12 * sin t ^ 2 * cos t - 6 * cos t ^ 3 - 36 * sin t * cos t ^ 2 + 18 * sin t ^ 3 +
      72 * sin t ^ 2 * cos t ^ 2 - 24 * sin t ^ 4, a, b] := by
  rw [show deriv collinearCurve = _ from funext fun u => (hasDerivAt_collinearCurve u).deriv]
  have hs := hasDerivAt_sin t
  have hc := hasDerivAt_cos t
  have hd := ((hc.pow 2).sub (hs.pow 2)).const_mul 2
  have hm := ((hs.pow 2).const_mul 2).mul hc
  refine ⟨_, _, (hasDerivAt_vec ((((((hc.pow 2).const_mul (-6)).mul hs).sub
    (((hs.pow 2).const_mul 18).mul hc)).add (((hs.pow 3).const_mul 24).mul hc)).congr_deriv ?_)
    ((hd.mul (hc.const_add 1)).sub hm) ((hd.mul (hc.const_sub 1)).add hm)).deriv⟩
  simp
  ring

theorem contDiff_collinearCurve : ContDiff ℝ ∞ collinearCurve :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val] <;> fun_prop)

/-- Where the product of sine and cosine vanishes they are `0` and `±1`. -/
theorem eq_of_mul_eq_zero {t : ℝ} (h : sin t * cos t = 0) :
    (sin t = 0 ∧ (cos t = 1 ∨ cos t = -1)) ∨ (cos t = 0 ∧ (sin t = 1 ∨ sin t = -1)) := by
  have h1 := sin_sq_add_cos_sq t
  rcases mul_eq_zero.1 h with h0 | h0
  · exact Or.inl ⟨h0, mul_self_eq_one_iff.1 (by rw [h0] at h1; linarith)⟩
  · exact Or.inr ⟨h0, mul_self_eq_one_iff.1 (by rw [h0] at h1; linarith)⟩

/-- The knot along this curve. -/
def collinearKnot : SpaceKnot :=
  Knot.Link.ofContDiff (fun _ => collinearCurve) (fun _ => contDiff_collinearCurve)
    (fun _ t => by simp [collinearCurve, cos_add_two_pi, sin_add_two_pi])
    (fun _ t h => by
      rw [(hasDerivAt_collinearCurve t).deriv] at h
      have h1 := congrArg (fun v : Space => v 1) h
      have h2 := congrArg (fun v : Space => v 2) h
      simp at h1 h2
      have h3 := sin_sq_add_cos_sq t
      have h4 : cos t ^ 2 = 1 / 2 := by linarith
      have h5 : sin t ^ 2 = 1 / 2 := by linarith
      rw [h4, h5] at h1
      have h6 : cos t = 0 := by linarith
      norm_num [h6] at h4)
    (fun i j s t h => by
      refine ⟨Subsingleton.elim i j, ?_⟩
      have h0 := congrArg (fun v : Space => v 0) h
      have h1 := congrArg (fun v : Space => v 1) h
      have h2 := congrArg (fun v : Space => v 2) h
      simp [collinearCurve] at h0 h1 h2
      have hm : sin s * cos s = sin t * cos t := by linarith
      have key : cos s = cos t ∧ sin s = sin t := by
        rcases eq_or_ne (sin t * cos t) 0 with he | he
        · rcases eq_of_mul_eq_zero he with ⟨a, b | b⟩ | ⟨a, b | b⟩ <;>
          rcases eq_of_mul_eq_zero (hm.trans he) with ⟨c, d | d⟩ | ⟨c, d | d⟩ <;>
          rw [a, b, c, d] at h0 ⊢ <;> first | (norm_num at h0; done) | norm_num
        · have hc : cos s = cos t := by
            have : sin t * cos t * (cos s - cos t) = 0 := by
              linear_combination (h1 - h2) / 4 - cos s * hm
            exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left he)
          rw [hc] at hm
          exact ⟨hc, mul_right_cancel₀ (right_ne_zero_of_mul he) hm⟩
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
        (Real.Angle.cos_sin_inj key.1 key.2 : (s : Real.Angle) = t)
      exact ⟨k, by linarith⟩)

theorem collinearKnot_apply : collinearKnot 0 = collinearCurve := rfl

/-- The chord from `(2, 0, 0)` to `(-2, 0, 0)`. -/
def wholeChord : ReebChord collinearKnot where
  start := (!₂[2, 0, 0], !₂[-1, 0, 0])
  length := 4
  length_pos := by norm_num
  start_mem := ⟨0, by simp [collinearKnot_apply, collinearCurve], norm_vec_eq_one (by ring),
    by rw [collinearKnot_apply, (hasDerivAt_collinearCurve _).deriv, inner_vec]; simp⟩
  finish_mem := ⟨π,
    by ext i; fin_cases i <;> norm_num [reebFlow, collinearKnot_apply, collinearCurve],
    norm_vec_eq_one (by ring),
    by rw [reebFlow, collinearKnot_apply, (hasDerivAt_collinearCurve _).deriv, inner_vec]; simp⟩

/-- Its half from `(2, 0, 0)` to the origin. -/
def nearChord : ReebChord collinearKnot where
  start := (!₂[2, 0, 0], !₂[-1, 0, 0])
  length := 2
  length_pos := two_pos
  start_mem := wholeChord.start_mem
  finish_mem := ⟨π / 2,
    by ext i; fin_cases i <;> norm_num [reebFlow, collinearKnot_apply, collinearCurve],
    norm_vec_eq_one (by ring),
    by rw [reebFlow, collinearKnot_apply, (hasDerivAt_collinearCurve _).deriv, inner_vec]; simp⟩

/-- Its half from the origin to `(-2, 0, 0)`. -/
def farChord : ReebChord collinearKnot where
  start := (0, !₂[-1, 0, 0])
  length := 2
  length_pos := two_pos
  start_mem := ⟨π / 2, by ext i; fin_cases i <;> simp [collinearKnot_apply, collinearCurve],
    norm_vec_eq_one (by ring),
    by rw [collinearKnot_apply, (hasDerivAt_collinearCurve _).deriv, inner_vec]; simp⟩
  finish_mem := ⟨π,
    by ext i; fin_cases i <;> norm_num [reebFlow, collinearKnot_apply, collinearCurve],
    norm_vec_eq_one (by ring),
    by rw [reebFlow, collinearKnot_apply, (hasDerivAt_collinearCurve _).deriv, inner_vec]; simp⟩

/-- The chord from `(12, 0, 0)` to `(-2, 0, 0)`. -/
def fullChord : ReebChord collinearKnot where
  start := (!₂[12, 0, 0], !₂[-1, 0, 0])
  length := 14
  length_pos := by norm_num
  start_mem := ⟨-(π / 2), by ext i; fin_cases i <;> norm_num [collinearKnot_apply, collinearCurve],
    norm_vec_eq_one (by ring),
    by rw [collinearKnot_apply, (hasDerivAt_collinearCurve _).deriv, inner_vec]; simp⟩
  finish_mem := by
    have h : reebFlow 14 ((!₂[12, 0, 0], !₂[-1, 0, 0]) : Phase) = wholeChord.finish :=
      Prod.ext (by ext i; fin_cases i <;> norm_num [reebFlow, ReebChord.finish, wholeChord]) rfl
    exact h ▸ wholeChord.finish_mem

/-- Its part from `(12, 0, 0)` to `(2, 0, 0)`. -/
def outerChord : ReebChord collinearKnot where
  start := (!₂[12, 0, 0], !₂[-1, 0, 0])
  length := 10
  length_pos := by norm_num
  start_mem := fullChord.start_mem
  finish_mem := by
    have h : reebFlow 10 ((!₂[12, 0, 0], !₂[-1, 0, 0]) : Phase) = wholeChord.start :=
      Prod.ext (by ext i; fin_cases i <;> norm_num [reebFlow, wholeChord]) rfl
    exact h ▸ wholeChord.start_mem

/-- The parameters of the last three points. -/
theorem parameter_collinearKnot {x : ℝ} (h : ∃ t, collinearCurve t = !₂[x, 0, 0]) :
    let t := parameter collinearKnot !₂[x, 0, 0]
    (x = 2 → cos t = 1 ∧ sin t = 0) ∧ (x = 0 → cos t = 0 ∧ sin t = 1) ∧
      (x = -2 → cos t = -1 ∧ sin t = 0) := by
  intro t
  have ht : collinearCurve t = !₂[x, 0, 0] := Function.invFun_eq h
  have h0 := congrArg (fun v : Space => v 0) ht
  have h1 := congrArg (fun v : Space => v 1) ht
  have h2 := congrArg (fun v : Space => v 2) ht
  simp only [collinearCurve, PiLp.toLp_apply, Matrix.cons_val] at h0 h1 h2
  rcases eq_of_mul_eq_zero (t := t) (by linarith) with ⟨a, b | b⟩ | ⟨a, b | b⟩ <;>
  · rw [a, b] at h0 ⊢
    refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩ <;> rw [hx] at h0 <;>
      first | (norm_num at h0; done) | norm_num

/-- The degree of the whole chord is two. -/
theorem degree_wholeChord : wholeChord.degree = 2 := by
  have e1 : wholeChord.finish.1 = !₂[-2, 0, 0] := by
    ext i
    fin_cases i <;> norm_num [ReebChord.finish, wholeChord, reebFlow]
  obtain ⟨c1, s1⟩ := (parameter_collinearKnot (x := 2) ⟨0, by simp [collinearCurve]⟩).1 rfl
  obtain ⟨c2, s2⟩ := (parameter_collinearKnot (x := -2)
    ⟨π, by norm_num [collinearCurve]⟩).2.2 rfl
  obtain ⟨a, b, h⟩ := deriv_deriv_collinearCurve (parameter collinearKnot !₂[2, 0, 0])
  obtain ⟨a', b', h'⟩ := deriv_deriv_collinearCurve (parameter collinearKnot !₂[-2, 0, 0])
  simp only [ReebChord.degree, ReebChord.hessian, e1,
    show wholeChord.start.1 = !₂[2, 0, 0] from rfl, collinearKnot_apply,
    (hasDerivAt_collinearCurve _).deriv, h, h', c1, s1, c2, s2, inner_sub_left, inner_vec,
    Matrix.det_fin_two_of, Matrix.trace_fin_two_of]
  norm_num

/-- The degree of its first half is zero. -/
theorem degree_nearChord : nearChord.degree = 0 := by
  have e1 : nearChord.finish.1 = !₂[0, 0, 0] := by
    ext i
    fin_cases i <;> norm_num [ReebChord.finish, nearChord, reebFlow]
  obtain ⟨c1, s1⟩ := (parameter_collinearKnot (x := 2) ⟨0, by simp [collinearCurve]⟩).1 rfl
  obtain ⟨c2, s2⟩ := (parameter_collinearKnot (x := 0)
    ⟨π / 2, by simp [collinearCurve]⟩).2.1 rfl
  obtain ⟨a, b, h⟩ := deriv_deriv_collinearCurve (parameter collinearKnot !₂[2, 0, 0])
  obtain ⟨a', b', h'⟩ := deriv_deriv_collinearCurve (parameter collinearKnot !₂[0, 0, 0])
  simp only [ReebChord.degree, ReebChord.hessian, e1,
    show nearChord.start.1 = !₂[2, 0, 0] from rfl, collinearKnot_apply,
    (hasDerivAt_collinearCurve _).deriv, h, h', c1, s1, c2, s2, inner_sub_left, inner_vec,
    Matrix.det_fin_two_of, Matrix.trace_fin_two_of]
  norm_num

/-- The degree of its second half is one. -/
theorem degree_farChord : farChord.degree = 1 := by
  have e0 : farChord.start.1 = !₂[0, 0, 0] := by
    ext i
    fin_cases i <;> simp [farChord]
  have e1 : farChord.finish.1 = !₂[-2, 0, 0] := by
    ext i
    fin_cases i <;> norm_num [ReebChord.finish, farChord, reebFlow]
  obtain ⟨c1, s1⟩ := (parameter_collinearKnot (x := 0)
    ⟨π / 2, by simp [collinearCurve]⟩).2.1 rfl
  obtain ⟨c2, s2⟩ := (parameter_collinearKnot (x := -2)
    ⟨π, by norm_num [collinearCurve]⟩).2.2 rfl
  obtain ⟨a, b, h⟩ := deriv_deriv_collinearCurve (parameter collinearKnot !₂[0, 0, 0])
  obtain ⟨a', b', h'⟩ := deriv_deriv_collinearCurve (parameter collinearKnot !₂[-2, 0, 0])
  simp only [ReebChord.degree, ReebChord.hessian, e0, e1, collinearKnot_apply,
    (hasDerivAt_collinearCurve _).deriv, h, h', c1, s1, c2, s2, inner_sub_left, inner_vec,
    Matrix.det_fin_two_of, Matrix.trace_fin_two_of]
  norm_num

end KnotContact.RigidDiscs

end
