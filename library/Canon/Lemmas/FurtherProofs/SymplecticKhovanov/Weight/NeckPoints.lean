/-
The points of a half disc in the coordinates of the neck.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.EdgeTerm
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckCoordinates

/-!
# Half discs as necks

The half disc about a point of the edges, without its centre, is a half strip in the coordinates of
the neck.

## Main results

* `SymplecticKhovanov.neckPoint_eq`: the neck in the coordinate about the point of the edges.
* `SymplecticKhovanov.exists_neckMap_eq`, `SymplecticKhovanov.exists_eq_neckMap`: the points of the
  half disc and of the half strip.
* `SymplecticKhovanov.neckPush_of_le`: the part of the half disc where nothing is pushed.
-/

open Complex HeegaardFloer SeidelSmith Set
open scoped Real

noncomputable section

namespace SymplecticKhovanov

variable {a r ρ : ℝ} {q y : ℝ × ℝ} {z : ℂ}

/-- The neck in the coordinate about the point of the edges. -/
theorem neckPoint_eq (b : Bool) (ρ : ℝ) (z : ℝ × ℝ) :
    neckPoint b ρ z = edgePoint b (ρ • neckMap z) := by cases b <;> rfl

/-- The points of the half disc lie on the neck. -/
theorem exists_neckMap_eq (hρ : 0 < ρ) (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    ∃ q : ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 ∧ ρ • neckMap q = equivRealProdCLM z ∧
      ρ * Real.exp (-(π * q.2)) = ‖z‖ := by
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have h1 := abs_le.1 (abs_arg_le_pi_div_two_iff.2 hz)
  have h2 : ρ * Real.exp (-(π * -(Real.log (‖z‖ / ρ) / π))) = ‖z‖ := by
    rw [mul_neg, neg_neg, mul_div_cancel₀ _ Real.pi_ne_zero, Real.exp_log (by positivity),
      mul_div_cancel₀ _ hρ.ne']
  have h3 : π * (1 / 2 + z.arg / π) = z.arg + π / 2 := by
    field_simp
    ring
  refine ⟨(1 / 2 + z.arg / π, -(Real.log (‖z‖ / ρ) / π)), ⟨?_, ?_⟩, Prod.ext ?_ ?_, h2⟩
  · have : -(1 / 2) ≤ z.arg / π := by rw [le_div_iff₀ Real.pi_pos]; linarith
    dsimp only
    linarith
  · have : z.arg / π ≤ 1 / 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith
    dsimp only
    linarith
  · change ρ * (Real.exp _ * Real.sin _) = z.re
    rw [← mul_assoc, h2, h3, Real.sin_add_pi_div_two, norm_mul_cos_arg]
  · change ρ * -(Real.exp _ * Real.cos _) = z.im
    rw [mul_neg, ← mul_assoc, h2, h3, Real.cos_add_pi_div_two, mul_neg, neg_neg, norm_mul_sin_arg]

/-- The points of the neck lie in the half disc. -/
theorem exists_eq_neckMap (hρ : 0 < ρ) (hy : y.1 ∈ Icc (0 : ℝ) 1) (hy' : 0 ≤ y.2) :
    ∃ z : ℂ, 0 ≤ z.re ∧ ‖z‖ ≤ ρ ∧ equivRealProdCLM z = ρ • neckMap y := by
  have h1 : equivRealProdCLM (equivRealProdCLM.symm (ρ • neckMap y)) = ρ • neckMap y :=
    equivRealProdCLM.apply_symm_apply _
  exact ⟨_, mul_nonneg hρ.le (mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hy.1) (mul_le_of_le_one_right Real.pi_pos.le hy.2))),
    (norm_eq_of_neckMap hρ.le h1).trans_le (mul_le_of_le_one_right hρ.le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg Real.pi_pos.le hy')))), h1⟩

/-- The coordinates of the neck are unique. -/
theorem eq_of_neckMap_eq (hρ : 0 < ρ) (hy : y.1 ∈ Icc (0 : ℝ) 1) (hq : q.1 ∈ Icc (0 : ℝ) 1)
    (h : ρ • neckMap y = ρ • neckMap q) : y = q := by
  have h0 : neckMap y = neckMap q := smul_right_injective _ hρ.ne' h
  have h1 := norm_neckMap_eq one_pos y
  rw [one_smul, h0, ← one_smul ℝ (neckMap q), norm_neckMap_eq one_pos, one_mul, one_mul,
    Real.exp_eq_exp, neg_inj] at h1
  have h2 : y.2 = q.2 := (mul_left_cancel₀ Real.pi_ne_zero h1).symm
  have h3 : -(Real.exp (-(π * y.2)) * Real.cos (π * y.1)) =
    -(Real.exp (-(π * q.2)) * Real.cos (π * q.1)) := congrArg Prod.snd h0
  rw [h2, neg_inj] at h3
  have h4 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : π * t ∈ Icc 0 π :=
    ⟨mul_nonneg Real.pi_pos.le ht.1, mul_le_of_le_one_right Real.pi_pos.le ht.2⟩
  exact Prod.ext (mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos (h4 hy) (h4 hq)
    (mul_left_cancel₀ (Real.exp_pos _).ne' h3))) h2

/-- Nothing is pushed on the first two thirds of the half circles. -/
theorem neckPush_of_le (h : 2 * z.im ≤ ‖z‖) : neckPush a r z = 0 := by
  rw [neckPush, Real.smoothTransition.zero_of_nonpos, mul_zero]
  have : z.im / ‖z‖ ≤ 1 / 2 := div_le_of_le_mul₀ (norm_nonneg _) (by norm_num) (by linarith)
  linarith

/-- These are the points with the angles up to `2 / 3`. -/
theorem im_lt_of_neckMap (hρ : 0 < ρ) (h : ρ • neckMap q = equivRealProdCLM z)
    (hq : q.1 ∈ Ico (0 : ℝ) (2 / 3)) : 2 * z.im < ‖z‖ := by
  have h1 : -(1 / 2) < Real.cos (π * q.1) := by
    have h2 : Real.cos (π * (2 / 3)) = -(1 / 2) := by
      rw [show π * (2 / 3) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [← h2]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by have := hq.1; positivity)
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hq.2])
  have h2 : z.im = ρ * -(Real.exp (-(π * q.2)) * Real.cos (π * q.1)) := congrArg Prod.snd h.symm
  have h3 : 0 < ρ * Real.exp (-(π * q.2)) := by positivity
  rw [norm_eq_of_neckMap hρ.le h.symm, h2]
  nlinarith

end SymplecticKhovanov
