/-
The state integral of the figure-eight knot as a one-dimensional one.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightTurned
import Canon.Lemmas.FurtherTheorems.StateIntegral.LineIntegral

/-!
# The state integral of the figure-eight knot

For the Neumann–Zagier matrices of the figure-eight knot and the parameters `l = (k, 0)`,
`m = (k', 0)` the state integral over the plane is a constant times the one-dimensional state
integral at `(A, B) = (1, 2)` with the parameters `k`, `k'`.

* `FurtherTheorems.StateIntegral.FigureEight.hasStateIntegral_pair_iff`
-/

noncomputable section

open Complex MeasureTheory AndersenKashaev

open scoped Real

namespace FurtherTheorems.StateIntegral.FigureEight

variable {b s : ℂ} {k k' : ℤ}

/-- **The state integral of the figure-eight knot** for the parameters `l = (k, 0)`, `m = (k', 0)`
is a constant times the one-dimensional state integral at `(A, B) = (1, 2)`.  It exists where the
real part of `k b - k' / b` is smaller than that of `(b + b⁻¹) / 2`. -/
theorem hasStateIntegral_pair_iff :
    HasStateIntegral (Matrix.of fun _ _ : Bool => 1) 1 (fun j => pair k 0 j - 1 / 2)
        (fun j => pair k' 0 j + 1 / 2) b
        (exp (-(π * I * (4 * (b ^ 2 + (b ^ 2)⁻¹) + 9) / 12)) * s) ↔
      |(frequency b k k').re| < width b / 2 ∧
        HasStateIntegral (fun _ _ : Unit => 1) (fun _ => 2) (fun _ => k) (fun _ => k') b s := by
  rw [hasStateIntegral_iff]
  have h1 : frequency b (pair k 0 true) (pair k' 0 true) = 0 := by simp [frequency]
  have h0 := exp_ne_zero (-(π * I * (4 * (b ^ 2 + (b ^ 2)⁻¹) + 9) / 12))
  set x := (frequency b k k').re with hx
  -- the value over a plane
  have hv (hb : 0 < b.re) {ε : Bool → ℝ} (h : ε ∈ planeHeights b (pair k 0) (pair k' 0)) :
      |x| < width b / 2 ∧
      HasStateIntegral (fun _ _ : Unit => 1) (fun _ => 2) (fun _ => k) (fun _ => k') b
        ((exp (-(π * I * (4 * (b ^ 2 + (b ^ 2)⁻¹) + 9) / 12)))⁻¹ *
          (exp (-(π * I * (((b + b⁻¹) / 2 - frequency b (pair k 0 true) (pair k' 0 true)) ^ 2 +
            1 / 4))) * ∫ t : ℝ, lineIntegrand b (pair k 0) (pair k' 0) (t + ε false * I))) := by
    obtain ⟨h2, h3⟩ := h
    obtain ⟨⟨h4, h5⟩, h6, h7⟩ := Bool.forall_bool.1 h2
    obtain ⟨⟨h8, h9⟩, h10, -⟩ := Bool.forall_bool.1 h3
    rw [pair_false, pair_false, ← hx] at h8 h9
    rw [h1, zero_re] at h10
    refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
    have hy : ε false ∈ lineHeights 1 2 b (frequency b k k') := by
      refine ⟨⟨h4, h5⟩, ?_, ?_⟩ <;> push_cast <;> rw [← hx] <;> linarith
    have := hasStateIntegral_of_mem_lineHeights (l := k) (m := k') hb hy
    rw [ofReal_one] at this
    convert this using 1
    have hb0 : b ≠ 0 := Complex.ne_zero_of_re_pos hb
    rw [inv_mul_eq_iff_eq_mul₀ h0]
    simp only [lineIntegrand_pair hb, integral_const_mul]
    rw [← mul_assoc, ← exp_add, h1, sub_zero]
    congr 2
    field_simp
    ring
  constructor
  · rintro ⟨hb, ⟨ε, hε⟩, hs⟩
    have := hv hb hε
    rwa [hs ε hε, inv_mul_cancel_left₀ h0] at this
  · rintro ⟨hx', h⟩
    obtain ⟨h2, h3⟩ := abs_lt.1 hx'
    have hb := h.1
    refine ⟨hb, ?_, fun ε hε => ?_⟩
    · obtain ⟨y, h4, h5⟩ := exists_between hx'
      obtain ⟨h6, h7⟩ := abs_lt.1 h4
      have h8 := (abs_nonneg _).trans_lt h4
      obtain ⟨δ, h9, h10⟩ := exists_between (max_lt (lt_min h8 (by linarith : 0 < y + x))
        (lt_min h7 (by linarith : x < y + x)))
      obtain ⟨h11, h12⟩ := max_lt_iff.1 h9
      obtain ⟨h13, h14⟩ := lt_min_iff.1 h10
      refine ⟨fun j => if j then width b / 2 - δ else y, Bool.forall_bool.2 ⟨?_, ?_⟩,
        Bool.forall_bool.2 ⟨?_, ?_⟩⟩ <;>
        simp only [Bool.false_eq_true, if_false, if_true, h1, zero_re, pair_false, ← hx] <;>
        constructor <;> linarith
    · obtain ⟨p, hp⟩ := h.2.1
      rw [← inv_mul_eq_iff_eq_mul₀ h0]
      exact ((hv hb hε).2.2.2 p hp).symm.trans (h.2.2 p hp)

end FurtherTheorems.StateIntegral.FigureEight

end
