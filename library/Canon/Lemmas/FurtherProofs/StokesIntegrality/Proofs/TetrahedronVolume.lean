/-
The volume of a positively oriented ideal tetrahedron.
-/
import Canon.Lemmas.Dilogarithm.Deriv
import Canon.Lemmas.FurtherTheory.KnotResurgence.QuadType.Proofs.Geometric
import Canon.Lemmas.KnotResurgence.IdealDeveloping.CuspCoordinates

/-!
# Positive volumes

One of the three edge parameters of a positively oriented ideal tetrahedron lies in the unit disc,
and there the Bloch–Wigner function is a sum of non-negative terms.
-/

noncomputable section

open UpperHalfSpace (edgeParameters)

namespace FurtherProofs.StokesIntegrality

/-- In the unit disc and above the real line the Bloch–Wigner function is positive. -/
theorem blochWigner_pos_of_norm_le_one {z : ℂ} (him : 0 < z.im) (hz : ‖z‖ ≤ 1) :
    0 < Complex.blochWigner z := by
  have harg : ∀ t : ℝ, 0 < t → (1 - t * z).arg < 0 := fun t ht => Complex.arg_neg_iff.2 (by
    simp only [Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul]
    linarith [mul_pos ht him])
  have h1 := harg 1 one_pos
  rw [Complex.ofReal_one, one_mul] at h1
  refine add_pos_of_pos_of_nonneg ?_
    (mul_nonneg_of_nonpos_of_nonpos h1.le (Real.log_nonpos (norm_nonneg z) hz))
  have hi := Complex.intervalIntegrable_dilog_integrand (z := z)
    (Complex.mem_slitPlane_iff.2 (.inr (by simpa using him.ne')))
  have h := Complex.imCLM.intervalIntegral_comp_comm hi
  simp only [Complex.imCLM_apply] at h
  rw [Complex.dilog, Complex.neg_im, ← h, ← intervalIntegral.integral_neg]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (IntervalIntegrable.neg ⟨hi.1.im, hi.2.im⟩) (fun t ht => ?_) one_pos
  rw [Complex.div_ofReal_im, Complex.log_im]
  exact neg_pos.2 (div_neg_of_neg_of_pos (harg t ht.1) ht.1)

/-- **The Bloch–Wigner function is positive above the real line.** -/
theorem blochWigner_pos {z : ℂ} (him : 0 < z.im) : 0 < Complex.blochWigner z := by
  have h0 : z ≠ 0 := fun h => by simp [h] at him
  have h1 : z ≠ 1 := fun h => by simp [h] at him
  obtain ⟨k, hk⟩ : ∃ k, ‖edgeParameters z k‖ ≤ 1 := by
    by_contra! hlt
    have hprod : edgeParameters z 0 * edgeParameters z 1 * edgeParameters z 2 = -1 := by
      have : 1 - z ≠ 0 := sub_ne_zero.2 h1.symm
      simp only [edgeParameters, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp
      ring
    have hn := congrArg norm hprod
    rw [norm_mul, norm_mul, norm_neg, norm_one] at hn
    nlinarith [hlt 0, hlt 1, hlt 2, mul_pos (sub_pos.2 (hlt 0)) (sub_pos.2 (hlt 1)),
      one_lt_mul (hlt 0).le (hlt 1)]
  rw [← FurtherTheory.QuadType.blochWigner_edgeParameters ⟨h0, h1⟩ k]
  exact blochWigner_pos_of_norm_le_one
    (TuraevViro.IdealDeveloping.edgeParameters_im_pos him k) hk

/-- The Bloch–Wigner function is not negative above or on the real line. -/
theorem blochWigner_nonneg {z : ℂ} (him : 0 ≤ z.im) : 0 ≤ Complex.blochWigner z := by
  rcases him.eq_or_lt with h | h
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = z := ⟨z.re, Complex.ext rfl h⟩
    exact (FurtherTheory.QuadType.blochWigner_ofReal x).ge
  · exact (blochWigner_pos h).le

end FurtherProofs.StokesIntegrality

end
