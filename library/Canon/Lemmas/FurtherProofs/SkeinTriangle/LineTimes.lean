/-
The times and places of the lines of the projective plane during three changes of a crossing.
-/
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Stretch
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Triple
import Canon.Lemmas.FurtherProofs.SkeinTriangle.VertexTimes

/-!
# Times and places of the lines

During three changes of a crossing the angle of a point of the projective plane tells the time.
This file bounds the times, and the places, of the lines through two of the three vertices.

## Main results

* `IsClock.symm_angle_mem_of_share_two`, `IsClock.symm_angle_mem_of_share_one`: the line joining
  two successive vertices is passed between the beginning of one change and the end of the next.
* `IsTripleCover.norm_lt_one`: the three lines lie over the unit ball.
-/

open Kirby (ProjectivePlane)
open FurtherProofs.InstantonKnot.Circuit
open scoped ContDiff Manifold
open Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

variable {τ : Fin 3 → ℝ} {c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞}

/-- The angles on the two lines through the first vertex. -/
private theorem arg_angle {k : Fin 3} (hk : k ≠ 0) {p : ProjectivePlane} (hp : imbalance p ≠ 0)
    (h : share k p = 0) : |Complex.arg (angle p)| ≤ 2 * Real.pi / 3 ∧
      (share 2 p = 0 → 0 ≤ Complex.arg (angle p)) ∧
        (share 1 p = 0 → Complex.arg (angle p) ≤ 0) := by
  have h1 (j) := re_angle_of_share_eq_zero j hp h
  have h2 := sum_share p
  have h3 := h1 0
  have h4 := congrArg₂ (· - ·) (h1 1) (h1 2)
  simp only [Fin.sum_univ_three, coe_root, Matrix.cons_val, map_one, mul_one, Complex.mul_re,
    Complex.conj_re, Complex.conj_im] at h2 h3 h4
  set S := (1 - share 0 p) ^ 2 + (1 - share 1 p) ^ 2 + (1 - share 2 p) ^ 2
  have h0 (j) := share_nonneg j p
  have hS : 0 < S ∧ 2 * (1 - share 0 p) ^ 2 ≤ S := by
    fin_cases k
    · exact (hk rfl).elim
    · have h6 : share 1 p = 0 := h
      constructor <;> nlinarith [h0 0, h0 2]
    · have h6 : share 2 p = 0 := h
      constructor <;> nlinarith [h0 0, h0 1]
  have h5 : |Complex.arg (angle p)| ≤ 2 * Real.pi / 3 := by
    by_contra! h5
    have h6 := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (Complex.abs_arg_le_pi _) h5
    rw [Real.cos_abs, Complex.cos_arg (angle p).coe_ne_zero, Circle.norm_coe, div_one,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three, h3] at h6
    have h7 : 3 * (1 - share 0 p) ^ 2 / S ≤ 3 / 2 := (div_le_iff₀ hS.1).2 (by linarith [hS.2])
    linarith
  have h6 : 0 < √(3 : ℝ) := by positivity
  refine ⟨h5, fun h7 => Complex.arg_nonneg_iff.2 (nonneg_of_mul_nonneg_left ?_ h6),
    fun h7 => ?_⟩
  · have h8 : (angle p : ℂ).im * √3 = 3 * share 1 p * (2 - share 1 p) / S := by
      rw [h7] at h4
      linear_combination h4
    rw [h8]
    exact div_nonneg (mul_nonneg (by linarith [h0 1]) (by linarith [h0 0])) hS.1.le
  · have h8 : -(angle p : ℂ).im * √3 = 3 * share 2 p * (2 - share 2 p) / S := by
      rw [h7] at h4
      linear_combination -h4
    have h9 : 0 ≤ -(angle p : ℂ).im := nonneg_of_mul_nonneg_left (h8.symm ▸
      div_nonneg (mul_nonneg (by linarith [h0 2]) (by linarith [h0 0])) hS.1.le) h6
    by_contra! h10
    have h11 := Real.sin_pos_of_pos_of_lt_pi h10
      (by linarith [(le_abs_self _).trans h5, Real.pi_pos])
    rw [Complex.sin_arg, Circle.norm_coe, div_one] at h11
    linarith

namespace IsClock

variable (hc : IsClock τ c) (h₁ : τ 2 + 1 ≤ τ 1) (h₀ : τ 1 + 1 ≤ τ 0)
include hc h₁ h₀

/-- The middle of the second change. -/
theorem arg_apply_one : Complex.arg (c (τ 1 + 1 / 2)) = 0 := by
  have h1 : clock (5 / 2 - (1 : Fin 3)) = 1 := by
    rw [clock, ← Circle.exp_two_pi]
    norm_num
  rw [hc.apply_eq h₁ h₀, h1, Circle.coe_one, Complex.arg_one]

/-- The time of a level. -/
private theorem symm_mem {z : Circle} {i j : Fin 3} (h : |Complex.arg z| ≤ 2 * Real.pi / 3)
    (hi : Complex.arg (c (τ i + 1 / 2)) ≤ Complex.arg z)
    (hj : Complex.arg z ≤ Complex.arg (c (τ j + 1 / 2))) : c.symm z ∈ Icc (τ i) (τ j + 1) := by
  have h2 : c (c.symm z) = z := c.right_inv (hc.target_eq.ge fun h2 => by
    rw [mem_singleton_iff.1 h2, Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one,
      abs_of_pos Real.pi_pos] at h
    linarith [Real.pi_pos])
  rw [← h2, (hc.strictMono_arg h₁ h₀).le_iff_le] at hi hj
  constructor <;> linarith

/-- The level of a point of the line through the first and the second vertex. -/
theorem symm_angle_mem_of_share_two {p : ProjectivePlane} (hp : imbalance p ≠ 0)
    (h : share 2 p = 0) : c.symm (angle p) ∈ Icc (τ 1) (τ 0 + 1) := by
  obtain ⟨h2, h3, -⟩ := arg_angle (by decide) hp h
  refine hc.symm_mem h₁ h₀ h2 ?_ ?_
  · rw [hc.arg_apply_one h₁ h₀]
    exact h3 h
  · rw [hc.arg_apply_zero h₁ h₀]
    exact (le_abs_self _).trans h2

/-- The level of a point of the line through the first and the third vertex. -/
theorem symm_angle_mem_of_share_one {p : ProjectivePlane} (hp : imbalance p ≠ 0)
    (h : share 1 p = 0) : c.symm (angle p) ∈ Icc (τ 2) (τ 1 + 1) := by
  obtain ⟨h2, -, h3⟩ := arg_angle (by decide) hp h
  refine hc.symm_mem h₁ h₀ h2 ?_ ?_
  · rw [hc.arg_apply_two h₁ h₀]
    exact (abs_le.1 h2).1
  · rw [hc.arg_apply_one h₁ h₀]
    exact h3 h

end IsClock

/-- The lines lie over the unit ball, where the changes take place. -/
theorem IsTripleCover.norm_lt_one {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    {Θ : ProjectivePlane → ℝ × ProjectivePlane} {β : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hΘ : IsTripleCover h τ c Θ β) (hh : IsSaddleRadius h) {p : ProjectivePlane}
    (hp : p ∈ cutPlane) {k : Fin 3} (hk : share k p = 0) : ‖(tripleProj c Θ p).2‖ < 1 := by
  by_contra! h1
  obtain ⟨r, hr⟩ := hΘ.exists_eq_monomial hp
  have h2 : share ((Equiv.swap 1 2).symm k) (Θ p).2 = 0 := by
    rw [hr, share_monomial_eq_zero_iff, Equiv.apply_symm_apply, hk]
  have h3 := congrArg Prod.fst (hΘ.coneMap_eq hp)
  have h4 : (tripleMap h τ (tripleProj c Θ p)).1 = 0 := by
    simp only [tripleMap, saddleMap, hh.eq_zero _ (show 7 / 8 ≤ ‖(tripleProj c Θ p).2‖ ^ 2 by
      nlinarith), Complex.ofReal_zero, zero_mul]
  rw [coneMap_fst, h4, mul_eq_zero, or_iff_right (Complex.ofReal_ne_zero.2 (hΘ.pos hp).ne')] at h3
  rw [share_eq_re_coneMap, h3] at h2
  norm_num at h2

end FurtherProofs.SkeinTriangle
