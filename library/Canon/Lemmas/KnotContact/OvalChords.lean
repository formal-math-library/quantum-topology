/-
Reeb chords of the ellipse.
-/
import Canon.Lemmas.KnotContact.FlowLines
import Canon.Lemmas.KnotContact.Oval
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Chords of the ellipse

* `KnotContact.deriv_parameter`: derivatives at the chosen parameter of a point of the knot.
* `KnotContact.hessian_det_ne_zero_ellipse`: the chords of the ellipse are nondegenerate.
-/

noncomputable section

namespace KnotContact

open scoped RealInnerProductSpace
open Real

/-- The first two derivatives at the parameter chosen for a point are those at any parameter. -/
theorem deriv_parameter (K : SpaceKnot) (s : ℝ) :
    deriv (K 0) (parameter K (K 0 s)) = deriv (K 0) s ∧
      deriv (deriv (K 0)) (parameter K (K 0 s)) = deriv (deriv (K 0)) s := by
  have h : K 0 (parameter K (K 0 s)) = K 0 s := Function.invFun_eq ⟨s, rfl⟩
  obtain ⟨-, k, hk⟩ := K.injective h
  have hp : ∀ {f : ℝ → Space}, Function.Periodic f (2 * π) → Function.Periodic (deriv f) (2 * π) :=
    fun {f} hf x => by rw [← deriv_comp_add_const, show (fun y => f (y + 2 * π)) = f from funext hf]
  have e : parameter K (K 0 s) = s + k * (2 * π) := by linarith
  rw [e]
  exact ⟨(hp (K.periodic 0)).int_mul k s, (hp (hp (K.periodic 0))).int_mul k s⟩

/-- The ends of a chord of the ellipse are opposite vertices. -/
theorem ellipse_chord_ends (c : ReebChord ellipse) :
    ∃ s t, ellipse 0 s = c.start.1 ∧ ellipse 0 t = c.finish.1 ∧
      sin t = -sin s ∧ cos t = -cos s ∧ sin s * cos s = 0 := by
  obtain ⟨s, hs, hn, hps⟩ := c.start_mem
  obtain ⟨t, ht, -, hpt⟩ := c.finish_mem
  have hd : ellipse 0 t - ellipse 0 s = c.length • c.start.2 := by
    rw [hs, ht]
    simp [reebFlow]
  have hne : ellipse 0 s ≠ ellipse 0 t := fun h => by
    rw [h, sub_self] at hd
    have := congrArg norm hd
    rw [norm_zero, norm_smul, hn, mul_one, Real.norm_of_nonneg c.length_pos.le] at this
    exact c.length_pos.ne this
  have h1 : ⟪ellipse 0 t - ellipse 0 s, deriv (ellipse 0) s⟫ = 0 := by
    rw [hd, real_inner_smul_left, hps, mul_zero]
  have h2 : ⟪ellipse 0 t - ellipse 0 s, deriv (ellipse 0) t⟫ = 0 := by
    rw [hd, real_inner_smul_left]
    exact mul_eq_zero_of_right _ hpt
  rw [deriv_ellipse, inner_sub_left, ellipse_apply, ellipse_apply, inner_vec, inner_vec] at h1 h2
  have es := sin_sq_add_cos_sq s
  have et := sin_sq_add_cos_sq t
  set a := sin s with ha
  set b := cos s with hb
  set a' := sin t with ha'
  set b' := cos t with hb'
  have e1 : -4 * a * (b' - b) + b * (a' - a) = 0 := by linarith
  have e2 : -4 * a' * (b' - b) + b' * (a' - a) = 0 := by linarith
  have hdet : a * b' - a' * b = 0 := by
    by_contra h
    have hx : b' - b = 0 := by
      have : (b' - b) * (-4 * (a * b' - a' * b)) = 0 := by linear_combination b' * e1 - b * e2
      exact (mul_eq_zero.1 this).resolve_right (by simpa using h)
    have hy : a' - a = 0 := by
      have : (a' - a) * (a * b' - a' * b) = 0 := by linear_combination a * e2 - a' * e1
      exact (mul_eq_zero.1 this).resolve_right h
    refine hne ?_
    rw [ellipse_apply, ellipse_apply, ← ha, ← hb, ← ha', ← hb', show b' = b by linarith,
      show a' = a by linarith]
  have hu : (a * a' + b * b') ^ 2 = 1 := by
    linear_combination (-(a * b' - a' * b)) * hdet + (a' ^ 2 + b' ^ 2) * es + et
  have hu' : a * a' + b * b' = -1 := by
    rcases sq_eq_one_iff.1 hu with h | h
    · exfalso
      have q : (a' - a) ^ 2 + (b' - b) ^ 2 = 0 := by linear_combination es + et - 2 * h
      obtain ⟨z1, z2⟩ : a' = a ∧ b' = b := by
        constructor <;> nlinarith only [q, sq_nonneg (a' - a), sq_nonneg (b' - b)]
      refine hne ?_
      rw [ellipse_apply, ellipse_apply, ← ha, ← hb, ← ha', ← hb', z1, z2]
    · exact h
  have q : (a' + a) ^ 2 + (b' + b) ^ 2 = 0 := by linear_combination es + et + 2 * hu'
  obtain ⟨z1, z2⟩ : a' = -a ∧ b' = -b := by
    constructor <;> nlinarith only [q, sq_nonneg (a' + a), sq_nonneg (b' + b)]
  rw [z1, z2] at e1
  exact ⟨s, t, hs, ht, z1, z2, by linarith⟩

/-- No two chords of the ellipse begin at one point: a chord ends at the opposite vertex. -/
theorem start_injective_ellipse :
    Function.Injective (ReebChord.start : ReebChord ellipse → Phase) := by
  have key : ∀ c : ReebChord ellipse, c.length = ‖(2 : ℝ) • c.start.1‖ := fun c => by
    obtain ⟨s, t, hs, ht, h1, h2, -⟩ := ellipse_chord_ends c
    obtain ⟨-, -, hn, -⟩ := c.start_mem
    have h3 : c.finish.1 = -c.start.1 := by
      rw [← hs, ← ht, ellipse_apply, ellipse_apply, h1, h2]
      ext i
      fin_cases i <;> simp
    have h4 : c.length • c.start.2 = -((2 : ℝ) • c.start.1) := by
      rw [eq_sub_of_add_eq' (h3 : c.start.1 + c.length • c.start.2 = -c.start.1), two_smul]
      abel
    rw [← norm_neg, ← h4, norm_smul, hn, mul_one, Real.norm_of_nonneg c.length_pos.le]
  exact fun c c' h => ReebChord.ext h (by rw [key, key, h])

/-- The Hessians at the chords of the ellipse are nondegenerate. -/
theorem det_hessian_ellipse_ne_zero (c : ReebChord ellipse) : c.hessian.det ≠ 0 := by
  obtain ⟨s, t, hs, e3, e4, e5, h3⟩ := ellipse_chord_ends c
  have hH : c.hessian = !![2 * sin s ^ 2 - 7 * cos s ^ 2, 4 * sin s ^ 2 + cos s ^ 2;
      4 * sin s ^ 2 + cos s ^ 2, 2 * sin s ^ 2 - 7 * cos s ^ 2] := by
    rw [ReebChord.hessian, ← hs, ← e3]
    simp only [(deriv_parameter ellipse s).1, (deriv_parameter ellipse s).2,
      (deriv_parameter ellipse t).1, (deriv_parameter ellipse t).2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [deriv_ellipse, deriv_deriv_ellipse, inner_sub_left, ellipse_apply, inner_vec, e4,
        e5, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      ring
  have es := sin_sq_add_cos_sq s
  rw [hH, Matrix.det_fin_two_of]
  rcases mul_eq_zero.1 h3 with e | e <;> rw [e] at es ⊢ <;> intro q <;> nlinarith

/-- The chords of the ellipse are nondegenerate. -/
theorem hessian_det_ne_zero_ellipse : HasNondegenerateChords ellipse :=
  ⟨encard_le_two_iff_injective_start.2 start_injective_ellipse, det_hessian_ellipse_ne_zero⟩

end KnotContact

end
