/-
The half angle at the suture of a thin cut, and changes of the half angle that move it to zero.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.HalfAngle

/-!
# Recentring the half angle

On the edge of a thin cut the sign of the cut depends on the angle only, and vanishes at one angle.
In terms of the tangent of half the angle an increasing change that is the identity far out moves
this angle to `-1`.

## Main results

* `FurtherProofs.PropertyP.exists_recentring`
* `FurtherProofs.PropertyP.exists_sutureAngle`
-/

noncomputable section

open Set Complex
open scoped ContDiff

namespace FurtherProofs.PropertyP

/-- **Recentring.** A smooth increasing function that is the identity far out has its zero at a
given point. -/
theorem exists_recentring {q : ℝ} (hq : q ≤ 0) :
    ∃ U : ℝ → ℝ, ContDiff ℝ ∞ U ∧ (∀ t, 0 < deriv U t) ∧ U q = 0 ∧ ∀ t, 1 - q ≤ |t| → U t = t := by
  have hd : ∀ t : ℝ, deriv (fun t : ℝ => t) t = 1 := fun t => deriv_id t
  have hl : ∀ t : ℝ, deriv (fun t : ℝ => (t - q) / 2) t = 1 / 2 := fun t => by
    rw [deriv_div_const, deriv_sub_const, hd]
  obtain ⟨V, hV, hV', hV0, hV1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := q - 1) (b := q) (f₀ := fun t => t) (f₁ := fun t => (t - q) / 2) (by linarith)
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _) contDiff_id.contDiffOn
    (by fun_prop) (fun t _ => by rw [hd]; exact one_pos)
    (fun t _ => by rw [hl]; norm_num) fun t ht => by linarith [ht.2]
  obtain ⟨U, hU, hU', hU0, hU1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := -q) (b := 1 - q) (f₀ := V) (f₁ := fun t => t) (by linarith) isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _) hV.contDiffOn contDiff_id.contDiffOn (fun t _ => hV' t)
    (fun t _ => by rw [hd]; exact one_pos) fun t ht => by
      rw [hV1 t (by linarith [ht.1])]
      linarith [ht.1]
  refine ⟨U, hU, hU', ?_, fun t ht => ?_⟩
  · rw [hU0 q (by linarith), hV1 q le_rfl, sub_self, zero_div]
  · rcases le_abs.1 ht with h | h
    · exact hU1 t h
    · rw [hU0 t (by linarith), hV0 t (by linarith)]

/-- The squared distance from `1` of a point of the circle, in terms of its half angle. -/
theorem normSq_ofHalfAngle_sub_one (p : ℝ) : normSq (ofHalfAngle p - 1) = 4 / (1 + p ^ 2) := by
  have h : (1 + p ^ 2) ≠ 0 := by positivity
  simp only [normSq_apply, ofHalfAngle, sub_re, sub_im, one_re, one_im]
  field_simp
  ring

/-- **The angle of the suture.** Where the squared distance from `1` times the height is `ε`, the
sign of the cut is that of the half angle minus a negative constant.  The height there is less than
one at the angle of the suture. -/
theorem exists_sutureAngle {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) :
    ∃ q < (0 : ℝ), ε * (1 + q ^ 2) < 4 ∧
      ∀ (z : ℂ) (h : ℝ), ‖z‖ = 1 → z ≠ 1 → normSq (z - 1) * h = ε →
        (0 < 2 * normSq (z - 1) - h * z.im ↔ q < halfAngle z) ∧
          (2 * normSq (z - 1) - h * z.im = 0 ↔ halfAngle z = q) := by
  set P : ℝ → ℝ := fun t => 16 + ε * (t * (1 + t ^ 2))
  have hP : StrictMono P := fun s t hst => by
    have h1 : s * (1 + s ^ 2) < t * (1 + t ^ 2) := by
      nlinarith [mul_pos (sub_pos.2 hst) (show 0 < 1 + (s ^ 2 + s * t + t ^ 2) by
        nlinarith [sq_nonneg (s + t), sq_nonneg s, sq_nonneg t])]
    simp only [P]
    nlinarith
  set b : ℝ := 16 / ε + 1
  have hb : 0 < b := by positivity
  obtain ⟨q, hq, hq0⟩ : (0 : ℝ) ∈ P '' Icc (-b) 0 :=
    intermediate_value_Icc (by linarith) (by fun_prop) ⟨by
      have h1 : ε * b = 16 + ε := by simp only [b]; field_simp
      simp only [P]
      nlinarith [mul_pos (mul_pos hε hb) (pow_pos hb 2)], by simp [P]⟩
  have hq1 : q < 0 := hq.2.lt_of_ne fun h => by simp [P, h] at hq0
  have hq2 : ε * (1 + q ^ 2) < 4 := by
    by_contra! h
    have h1 : -q * (ε * (1 + q ^ 2)) = 16 := by
      simp only [P] at hq0
      linarith
    have h2 : -q ≤ 4 := by nlinarith
    nlinarith
  refine ⟨q, hq1, hq2, fun z h hz hz1 hh => ?_⟩
  set p := halfAngle z
  have h1 : 1 + p ^ 2 ≠ 0 := by positivity
  have h2 : 2 * normSq (z - 1) - h * z.im = P p / (2 * (1 + p ^ 2)) := by
    rw [← ofHalfAngle_halfAngle hz hz1, normSq_ofHalfAngle_sub_one] at hh ⊢
    have h3 : h = ε * (1 + p ^ 2) / 4 := by
      rw [div_mul_eq_mul_div, div_eq_iff h1] at hh
      linarith
    rw [h3]
    simp only [P, ofHalfAngle]
    field_simp
    ring
  have h3 : 0 < 2 * (1 + p ^ 2) := by positivity
  rw [h2, div_pos_iff_of_pos_right h3, div_eq_zero_iff, or_iff_left h3.ne', ← hq0, hP.lt_iff_lt,
    hP.injective.eq_iff]
  exact ⟨Iff.rfl, Iff.rfl⟩

end FurtherProofs.PropertyP
