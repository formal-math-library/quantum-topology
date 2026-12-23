/-
A closed curve along the handle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Depth
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Laws

/-!
# The curve along the handle

## Main result

* `FurtherProofs.InstantonKnot.Handle.exists_loop`: a closed curve in the plane with a handle that
  goes through the handle once.
-/

open Set Real

noncomputable section

namespace FurtherProofs.InstantonKnot.Handle

open PropertyP

/-- **A closed curve through the handle.** -/
theorem exists_loop : ∃ c : ℝ → ℝ × EuclideanSpace ℝ (Fin 3),
    IsClosedCurve {p | level p = 0 ∧ ‖p.2‖ < 1} c ∧ HasDegree turn c (-1) := by
  let m (s : ℝ) : ℝ := max (sin (2 * π * s)) 0
  let c (s : ℝ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
    (m s, !₂[cos (2 * π * s) / 2, √(1 / 4 - depth (m s)) / 2, 0])
  have hm : Continuous m := by fun_prop
  have hd (s : ℝ) : √(1 / 4 - depth (m s)) ^ 2 = 1 / 4 - depth (m s) :=
    sq_sqrt (by linarith [depth_le (m s)])
  have h1 (s : ℝ) : sin (2 * π * (s + 1)) = sin (2 * π * s) := by
    rw [mul_add, mul_one, sin_add_two_pi]
  have h2 (s : ℝ) : cos (2 * π * (s + 1)) = cos (2 * π * s) := by
    rw [mul_add, mul_one, cos_add_two_pi]
  have h3 (s : ℝ) : spread (c s) =
      (m s ^ 2 + cos (2 * π * s) ^ 2 - 1) ^ 2 + (1 / 4 - depth (m s)) := by
    rw [← hd]
    simp [spread, c]
    ring
  refine ⟨c, ⟨?_, fun s => ?_, fun s => ⟨?_, ?_⟩⟩,
    fun s => 1 / 2 - s - ‖(s : UnitAddCircle)‖, ?_, fun s => ?_, fun s => ?_⟩
  · have := continuous_depth
    fun_prop
  · simp only [c, m, h1, h2]
  · rcases le_total 0 (sin (2 * π * s)) with h | h
    · refine level_eq_zero (le_max_right _ _) ((h3 s).trans ?_)
      rw [show m s = sin (2 * π * s) from max_eq_left h, sin_sq_add_cos_sq]
      simp [c, m, h]
    · have h4 : m s = 0 := max_eq_right h
      refine level_eq_zero_of_le h4 ?_
      rw [h3, h4, depth_of_nonpos le_rfl]
      nlinarith
  · have h4 : ‖(c s).2‖ ^ 2 = cos (2 * π * s) ^ 2 / 4 + (1 / 4 - depth (m s)) / 4 := by
      rw [← hd, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [c, div_pow]
      ring
    refine (sq_lt_one_iff₀ (norm_nonneg _)).1 (h4.trans_lt ?_)
    linarith [cos_sq_le_one (2 * π * s), depth_nonneg (m s)]
  · exact (continuous_const.sub continuous_id).sub (continuous_norm.comp continuous_quotient_mk')
  · simp
    ring
  · have h4 : sin (2 * π * s) = sin (2 * π * (s - round s)) := by
      rw [← sin_sub_int_mul_two_pi _ (round s)]
      ring_nf
    have h5 := abs_le.1 (abs_sub_round s)
    have h6 := Complex.exp_int_mul_two_pi_mul_I (round s)
    beta_reduce
    rw [UnitAddCircle.norm_eq]
    rcases le_total 0 (s - round s) with h | h
    · have h7 : 0 ≤ sin (2 * π * s) :=
        h4 ▸ sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
      have h8 : turn (c s) = (sin (2 * π * s) + cos (2 * π * s) * Complex.I) ^ 2 := by
        have h9 : (c s).1 = sin (2 * π * s) := max_eq_left h7
        rw [turn, h9]
        have h10 := sin_sq_add_cos_sq (2 * π * s)
        split_ifs with h0
        · rw [h0] at h10 ⊢
          have h11 : (cos (2 * π * s) : ℂ) ^ 2 = 1 := by
            norm_cast
            linarith
          rw [Complex.ofReal_zero, zero_add, mul_pow, h11, Complex.I_sq, one_mul]
        · have h11 : (sin (2 * π * s) : ℂ) ^ 2 + 4 * ((cos (2 * π * s) / 2 : ℝ) : ℂ) ^ 2 = 1 := by
            norm_cast
            linarith
          rw [show (c s).2 0 = cos (2 * π * s) / 2 from rfl, h11]
          push_cast
          ring
      have h9 : (2 * π * ((1 / 2 - s - (s - round s) : ℝ) : ℂ) * Complex.I) =
          π * Complex.I + (2 : ℕ) * (-(2 * π * s) * Complex.I) +
            round s * (2 * π * Complex.I) := by
        push_cast
        ring
      rw [h8, abs_of_nonneg h, h9, Complex.exp_add, Complex.exp_add, h6, Complex.exp_pi_mul_I,
        Complex.exp_nat_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      push_cast
      linear_combination (Complex.cos (2 * π * s) ^ 2 + Complex.sin (2 * π * s) ^ 2) * Complex.I_sq
    · have h7 : sin (2 * π * s) ≤ 0 :=
        h4 ▸ sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
      have h9 : (2 * π * ((1 / 2 - s - -(s - round s) : ℝ) : ℂ) * Complex.I) =
          π * Complex.I - round s * (2 * π * Complex.I) := by
        push_cast
        ring
      rw [turn, if_pos (max_eq_right h7), abs_of_nonpos h, h9, Complex.exp_sub, h6,
        Complex.exp_pi_mul_I, div_one]

end FurtherProofs.InstantonKnot.Handle
