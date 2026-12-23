/-
Weighted sums of operators that multiply as the labels of a fusion theory fuse.
-/
import Canon.Lemmas.FusionTheory.Duality
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Star.Module

/-!
# The projection `D⁻² ∑_s d_s B^s`

Operators `B s`, one for each label of a fusion theory, that multiply as the labels fuse and
whose adjoints are the operators of the dual labels give, weighted by the quantum dimensions over
`D² = ∑_s d_s²`, a self-adjoint idempotent. This is the argument by which the plaquette operators
of string-net models are orthogonal projections.

## Main results

* `FusionTheory.isStarProjection_weightedSum`
-/

namespace FusionTheory

variable {M : Type*} [Fintype M] [DecidableEq M] (T : FusionTheory M) {A : Type*} [Ring A]
  [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (B : M → A)

/-- The weighted sum `D⁻² ∑_s d_s B^s` of operators that multiply as the labels fuse, the adjoint
of `B^s` being the operator of the dual label, is a self-adjoint idempotent. -/
theorem isStarProjection_weightedSum
    (hmul : ∀ s t, B s * B t = ∑ u, (Fintype.card (T.V s t u) : ℂ) • B u)
    (hstar : ∀ s, star (B s) = B (T.dual s)) :
    IsStarProjection
      (((∑ s, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ • ∑ s, (T.qdim s : ℂ) • B s) := by
  set D := ((∑ s, T.qdim s * T.qdim s : ℝ) : ℂ)
  have hD : D ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Finset.sum_pos (fun s _ => mul_pos (T.qdim_pos s) (T.qdim_pos s)) ⟨T.one, Finset.mem_univ _⟩).ne'
  have hsq : (∑ s, (T.qdim s : ℂ) • B s) * ∑ s, (T.qdim s : ℂ) • B s =
      D • ∑ s, (T.qdim s : ℂ) • B s := by
    calc (∑ s, (T.qdim s : ℂ) • B s) * ∑ s, (T.qdim s : ℂ) • B s
        = ∑ u, (∑ s, ∑ t, ((T.qdim s * T.qdim t * Fintype.card (T.V s t u) : ℝ) : ℂ)) • B u := by
          simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, hmul, Finset.smul_sum,
            smul_smul, Finset.sum_smul]
          rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
          push_cast
          ring_nf
      _ = _ := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [smul_smul]
          congr 1
          simp only [D, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
            T.sum_qdim_mul_qdim_mul_card_V]
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, smul_mul_smul_comm, hsq, smul_smul, mul_assoc, inv_mul_cancel₀ hD,
      mul_one]
  · have hsum : star (∑ s, (T.qdim s : ℂ) • B s) = ∑ s, (T.qdim s : ℂ) • B s := by
      simp only [star_sum, star_smul, hstar, Complex.star_def, Complex.conj_ofReal]
      exact Fintype.sum_equiv ⟨T.dual, T.dual, T.dual_dual, T.dual_dual⟩ _ _
        fun s => by simp [T.qdim_dual s]
    rw [IsSelfAdjoint, star_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal, hsum]

end FusionTheory
