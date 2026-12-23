/-
The elliptic estimates of the operators on sections over the cylinder.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.Closure

/-!
# Elliptic estimates

Let an elliptic operator between Banach spaces extend the operator `D` on the smooth sections with
compact support, and let another operator on the same Banach space also bound its norm.  Then on
smooth sections each of the two operators is bounded by the other and by the section itself.  For
the covariant derivative these are the elliptic estimates of `D`.

## Main result

* `SingularInstanton.SobolevData.IsClosure.exists_le`: **the elliptic estimates**.
-/

open scoped NNReal ENNReal

namespace SingularInstanton.SobolevData

variable {S : SobolevData} {ε : ℝ}

/-- The norm of the element given by a section. -/
theorem SquareSpace.Is.normSq_eq {N : PairPath → ℝ → Quaternion ℝ → ℝ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : S.SquareSpace N ε Y} {u : SectionClass} {y : Y}
    (h : A.Is u y) : S.normSq N ε u = ENNReal.ofReal (‖y‖ ^ 2) := by
  have h1 := A.normSq_eq (A.equiv.symm y)
  rwa [A.equiv.apply_symm_apply, show (A.equiv.symm y : SectionClass) = u from h] at h1

variable {E Y Z W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {A : S.SquareSpace S.norm ε Y} {B : S.SquareSpace S.valueNorm ε Z}
  {i : E →L[ℝ] Y} {D : PairPath → PairPath} {L : E →L[ℝ] Z}

/-- An operator is bounded by one which bounds the norm. -/
private theorem exists_ofReal_le {P : E →L[ℝ] W} (hP : ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * (‖i x‖ + ‖P x‖))
    (L : E →L[ℝ] Z) : ∃ C : ℝ≥0, ∀ x, ENNReal.ofReal (‖L x‖ ^ 2) ≤
      C * (ENNReal.ofReal (‖i x‖ ^ 2) + ENNReal.ofReal (‖P x‖ ^ 2)) := by
  obtain ⟨C, hC⟩ := hP
  refine ⟨(2 * (‖L‖ * C) ^ 2).toNNReal, fun x => ?_⟩
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_mul (by positivity))
  have h1 : ‖L x‖ ≤ ‖L‖ * C * (‖i x‖ + ‖P x‖) := by
    rw [mul_assoc]
    exact (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg L))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow] at h2
  nlinarith [mul_nonneg (sq_nonneg (‖L‖ * C)) (sq_nonneg (‖i x‖ - ‖P x‖))]

/-- **The elliptic estimates**: on smooth sections with compact support the operator `D` and an
operator whose norm is `N` bound each other. -/
theorem IsClosure.exists_le (h : IsClosure A B i D L) {P : E →L[ℝ] W} {N : PairPath → ℝ≥0∞}
    (hP : ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * (‖i x‖ + ‖P x‖))
    (hN : ∀ φ ∈ S.testSections, ∀ x, A.Is (toClass φ) (i x) → N φ = ENNReal.ofReal (‖P x‖ ^ 2)) :
    ∃ C : ℝ≥0, ∀ φ ∈ S.testSections,
      S.normSq S.valueNorm ε (toClass (D φ)) ≤ C * (S.normSq S.norm ε (toClass φ) + N φ) ∧
        N φ ≤ C * (S.normSq S.norm ε (toClass φ) + S.normSq S.valueNorm ε (toClass (D φ))) := by
  obtain ⟨C, hC⟩ := exists_ofReal_le hP L
  obtain ⟨C', hC'⟩ := exists_ofReal_le h.exists_norm_le P
  refine ⟨max C C', fun φ hφ => ?_⟩
  obtain ⟨x, h1, h2⟩ := h.exists_test hφ
  rw [hN φ hφ x h1, h1.normSq_eq, h2.normSq_eq]
  exact ⟨(hC x).trans (by gcongr; exact le_max_left _ _),
    (hC' x).trans (by gcongr; exact le_max_right _ _)⟩

end SingularInstanton.SobolevData
