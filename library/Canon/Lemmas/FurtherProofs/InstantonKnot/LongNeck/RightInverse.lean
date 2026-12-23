/-
Operators in several pieces which have right inverses.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.Parametrix

/-!
# Right inverses from pieces

An operator which finitely many pairs of cut-off and glueing maps almost split into operators with
right inverses has a right inverse.  Its bound only depends on those of the pieces, so it is the
same for all connections near a chain of regular solutions, however long the necks between them are.

## Main results

* `FurtherProofs.InstantonKnot.exists_rightInverse_of_norm_le`: the right inverse from an
  approximate one.
* `FurtherProofs.InstantonKnot.exists_rightInverse_of_pieces`: pieces.
-/

open FurtherProofs.PropertyP (IsPiece)

namespace FurtherProofs.InstantonKnot

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **An operator with an approximate right inverse has a right inverse.** -/
theorem exists_rightInverse_of_norm_le {D : X →L[ℝ] Y} {P : Y →L[ℝ] X}
    (h : ∀ w, ‖D (P w) - w‖ ≤ 1 / 2 * ‖w‖) :
    ∃ R : Y →L[ℝ] X, (∀ w, D (R w) = w) ∧ ∀ w, ‖R w‖ ≤ 2 * ‖P‖ * ‖w‖ := by
  have hn : ‖(1 : Y →L[ℝ] Y) - D.comp P‖ ≤ 1 / 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => by
      have h1 := h w
      rw [norm_sub_rev] at h1
      simpa using h1
  obtain ⟨U, hU⟩ : IsUnit (D.comp P) := by
    simpa using isUnit_one_sub_of_norm_lt_one (hn.trans_lt (by norm_num))
  have h1 (w : Y) : D (P ((↑U⁻¹ : Y →L[ℝ] Y) w)) = w := by
    have h2 := congrArg (fun T : Y →L[ℝ] Y => T w) U.mul_inv
    rw [hU] at h2
    exact h2
  refine ⟨P.comp (↑U⁻¹ : Y →L[ℝ] Y), h1, fun w => ?_⟩
  have h2 := h ((↑U⁻¹ : Y →L[ℝ] Y) w)
  rw [h1] at h2
  have h3 : ‖(↑U⁻¹ : Y →L[ℝ] Y) w‖ ≤ 2 * ‖w‖ := by
    linarith [norm_sub_norm_le ((↑U⁻¹ : Y →L[ℝ] Y) w) w,
      norm_sub_rev ((↑U⁻¹ : Y →L[ℝ] Y) w) w]
  calc ‖P ((↑U⁻¹ : Y →L[ℝ] Y) w)‖ ≤ ‖P‖ * (2 * ‖w‖) :=
        (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg P))
    _ = 2 * ‖P‖ * ‖w‖ := by ring

variable {ι : Type*} [Fintype ι] {X' Y' : ι → Type*} [∀ i, NormedAddCommGroup (X' i)]
  [∀ i, NormedSpace ℝ (X' i)] [∀ i, NormedAddCommGroup (Y' i)] [∀ i, NormedSpace ℝ (Y' i)]

/-- **Right inverses from pieces.** -/
theorem exists_rightInverse_of_pieces {D : X →L[ℝ] Y} {D' : ∀ i, X' i →L[ℝ] Y' i}
    {cut : ∀ i, X →L[ℝ] X' i} {cutF : ∀ i, Y →L[ℝ] Y' i} {glue : ∀ i, X' i →L[ℝ] X}
    {glueF : ∀ i, Y' i →L[ℝ] Y} {R : ∀ i, Y' i →L[ℝ] X' i} {ε c : ℝ}
    (h : ∀ i, IsPiece D (D' i) (cut i) (cutF i) (glue i) (glueF i) ε)
    (hsum : ∀ w, ∑ i, glueF i (cutF i w) = w) (hR : ∀ i w, D' i (R i w) = w)
    (hc : ∀ i w, ‖R i w‖ ≤ c * ‖w‖) (hc0 : 0 ≤ c) (hε : 0 ≤ ε)
    (hsmall : 2 * (Fintype.card ι * (c * ε)) ≤ 1) :
    ∃ P : Y →L[ℝ] X, (∀ w, D (P w) = w) ∧ ∀ w, ‖P w‖ ≤ 4 * (Fintype.card ι * c) * ‖w‖ := by
  have h1 (i : ι) (w : Y) : ‖R i (cutF i w)‖ ≤ c * ‖w‖ :=
    (hc i _).trans (mul_le_mul_of_nonneg_left ((h i).norm_cutF w) hc0)
  set P : Y →L[ℝ] X := ∑ i, (glue i).comp ((R i).comp (cutF i)) with hP
  have hPw (w : Y) : P w = ∑ i, glue i (R i (cutF i w)) := by simp [hP]
  have hPn : ‖P‖ ≤ 2 * (Fintype.card ι * c) :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => by
      rw [hPw]
      refine (norm_sum_le_of_le Finset.univ fun i _ => ((h i).norm_glue _).trans
        (mul_le_mul_of_nonneg_left (h1 i w) zero_le_two)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
  obtain ⟨Q, hQ, hQn⟩ := exists_rightInverse_of_norm_le (D := D) (P := P) fun w => by
    have h2 : D (P w) - w = ∑ i, (D (glue i (R i (cutF i w))) - glueF i (cutF i w)) := by
      rw [Finset.sum_sub_distrib, hsum, hPw, map_sum]
    rw [h2]
    refine (norm_sum_le_of_le (n := fun _ => c * ε * ‖w‖) Finset.univ fun i _ => ?_).trans ?_
    · have h3 := (h i).comm_glue (R i (cutF i w))
      rw [hR] at h3
      exact h3.trans ((mul_le_mul_of_nonneg_left (h1 i w) hε).trans_eq (by ring))
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      nlinarith [norm_nonneg w]
  exact ⟨Q, hQ, fun w => (hQn w).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w))⟩

end FurtherProofs.InstantonKnot
