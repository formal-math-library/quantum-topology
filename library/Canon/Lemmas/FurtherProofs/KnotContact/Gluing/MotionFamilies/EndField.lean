/-
The vector fields that move points of the real line and dilate about them.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Motion
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The fields that move points of the real line

The functions `bump` are smooth, and the fields `endField` are real affine near the points that they
move and vanish far from them.
-/

open Set Filter Topology Metric
open scoped ContDiff

namespace KnotContact.Gluing

section Bump

variable {a ρ : ℝ} {z : ℂ}

theorem bump_nonneg : 0 ≤ bump a ρ z :=
  Real.smoothTransition.nonneg _

theorem bump_le_one : bump a ρ z ≤ 1 :=
  Real.smoothTransition.le_one _

theorem bump_eq_one (hρ : 0 < ρ) (h : ‖z - a‖ ≤ ρ) : bump a ρ z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith [(div_le_one hρ).2 h])

theorem bump_eq_zero (hρ : 0 < ρ) (h : 2 * ρ ≤ ‖z - a‖) : bump a ρ z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith [(le_div_iff₀ hρ).2 h])

theorem contDiff_bump (hρ : 0 < ρ) : ContDiff ℝ ∞ (bump a ρ) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z = a
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds z hρ] with w hw
    exact bump_eq_one hρ (by simpa [hz, dist_eq_norm] using (mem_ball.1 hw).le)
  · exact Real.smoothTransition.contDiffAt.comp z (contDiffAt_const.sub
      (((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hz)).div_const ρ))

end Bump

/-- The derivative of a smooth map at the boundary of an open set where it is affine. -/
theorem fderiv_eq_of_mem_closure {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) {S : Set ℂ} (hS : IsOpen S)
    {a b : ℂ} {c : ℝ} (h : ∀ z ∈ S, X z = b + c * (z - a)) {z : ℂ} (hz : z ∈ closure S) :
    fderiv ℝ X z = c • .id ℝ ℂ := by
  refine closure_minimal (t := {z | fderiv ℝ X z = c • .id ℝ ℂ}) (fun w hw => ?_)
    (isClosed_eq (hX.continuous_fderiv (by simp)) continuous_const) hz
  have h1 : X =ᶠ[𝓝 w] fun z => b + c • (z - a) := by
    filter_upwards [hS.mem_nhds hw] with v hv
    rw [h v hv, Complex.real_smul]
  exact h1.fderiv_eq.trans ((((hasFDerivAt_id w).sub_const a).const_smul c).const_add b).fderiv

section EndField

variable {k : ℕ} {x : Fin k → ℝ} {ρ : ℝ} {z : ℂ} {i : Fin k}

theorem le_norm_sub_of_ne (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|) (hz : ‖z - x i‖ ≤ 2 * ρ)
    {j : Fin k} (hij : j ≠ i) : 2 * ρ ≤ ‖z - x j‖ := by
  have h1 := hx j i hij
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
    ← sub_sub_sub_cancel_left (x i : ℂ) (x j) z] at h1
  linarith [norm_sub_le (z - x i) (z - x j)]

theorem endField_eq (hρ : 0 < ρ) (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|) (hz : ‖z - x i‖ ≤ ρ)
    (j : Fin k × Fin 2) : endField x ρ j z =
      (if j.1 = i ∧ j.2 = 0 then ρ else 0 : ℝ) +
        (if j.1 = i ∧ j.2 ≠ 0 then 1 else 0 : ℝ) * (z - x i) := by
  by_cases hj : j.1 = i
  · rw [endField, hj, bump_eq_one hρ hz, one_smul]
    by_cases h0 : j.2 = 0 <;> simp [h0]
  · rw [endField, bump_eq_zero hρ (le_norm_sub_of_ne hx (by linarith) hj)]
    simp [hj]

theorem endField_eq_zero (hρ : 0 < ρ) (hz : ∀ i, 2 * ρ ≤ ‖z - x i‖) (j : Fin k × Fin 2) :
    endField x ρ j z = 0 := by
  rw [endField, bump_eq_zero hρ (hz _), zero_smul]

theorem contDiff_endField (hρ : 0 < ρ) (j : Fin k × Fin 2) : ContDiff ℝ ∞ (endField x ρ j) := by
  refine (contDiff_bump hρ).smul ?_
  split_ifs
  · exact contDiff_const
  · exact contDiff_id.sub contDiff_const

theorem im_endField (j : Fin k × Fin 2) (s : ℝ) : (endField x ρ j s).im = 0 := by
  rw [endField, Complex.smul_im]
  split_ifs <;> simp

theorem sum_bump_eq_zero (hρ : 0 < ρ) (hz : ∀ i, ρ ≤ ‖z - x i‖) : ∑ i, bump (x i) (ρ / 2) z = 0 :=
  Finset.sum_eq_zero fun i _ => bump_eq_zero (half_pos hρ) (by linarith [hz i])

theorem sum_bump_eq (hρ : 0 < ρ) (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|) (hz : ‖z - x i‖ ≤ ρ) :
    ∑ i, bump (x i) (ρ / 2) z = bump (x i) (ρ / 2) z :=
  Finset.sum_eq_single i (fun j _ hj => bump_eq_zero (half_pos hρ)
    (by linarith [le_norm_sub_of_ne hx (by linarith) hj])) (by simp)

theorem sum_bump_mem (hρ : 0 < ρ) (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|) :
    ∑ i, bump (x i) (ρ / 2) z ∈ Icc 0 1 := by
  by_cases h : ∀ i, ρ ≤ ‖z - x i‖
  · simp [sum_bump_eq_zero hρ h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [sum_bump_eq hρ hx hi.le]
    exact ⟨bump_nonneg, bump_le_one⟩

theorem fderiv_endField (hρ : 0 < ρ) (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|) (hz : ‖z - x i‖ ≤ ρ)
    (j : Fin k × Fin 2) : fderiv ℝ (endField x ρ j) z =
      (if j.1 = i ∧ j.2 ≠ 0 then 1 else 0 : ℝ) • .id ℝ ℂ := by
  refine fderiv_eq_of_mem_closure (contDiff_endField hρ j) (isOpen_ball (x := (x i : ℂ)) (ε := ρ))
    (fun w hw => endField_eq hρ hx (mem_ball_iff_norm.1 hw).le j) ?_
  rwa [closure_ball _ hρ.ne', mem_closedBall_iff_norm]

theorem norm_add_sub_self (hρ : 0 < ρ) : ‖((x i + ρ : ℝ) : ℂ) - x i‖ = ρ := by
  simp [abs_of_pos hρ]

theorem le_norm_add_sub (hρ : 0 < ρ) (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|) (j : Fin k) :
    ρ ≤ ‖((x i + ρ : ℝ) : ℂ) - x j‖ := by
  have h1 := norm_add_sub_self (x := x) (i := i) hρ
  by_cases h : j = i
  · rw [h, h1]
  · linarith [le_norm_sub_of_ne hx (h1.trans_le (by linarith)) h]

end EndField

end KnotContact.Gluing
