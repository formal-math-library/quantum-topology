import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Signatures of quadratic forms over ordered fields

The signature of an orthogonal sum is the sum of the signatures, and a nondegenerate form with an
isotropic subspace of half the dimension has signature zero.
-/

namespace Published2.AlgebraicConcordance

open Module QuadraticMap QuadraticForm

variable {k M N : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k] [AddCommGroup M]
  [Module k M] [AddCommGroup N] [Module k N]

omit [LinearOrder k] [IsStrictOrderedRing k] in
/-- The weighted sum of squares in two groups of variables. -/
theorem equivalent_weightedSumSquares_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → k)
    (w' : κ → k) : Equivalent ((weightedSumSquares k w).prod (weightedSumSquares k w'))
      (weightedSumSquares k (Sum.elim w w')) :=
  ⟨{ (LinearEquiv.sumArrowLequivProdArrow ι κ k k).symm with
    map_app' := fun x => by
      rw [prod_apply, weightedSumSquares_apply, weightedSumSquares_apply, weightedSumSquares_apply,
        Fintype.sum_sum_type]
      rfl }⟩

/-- The positive index of an orthogonal sum. -/
theorem sigPos_prod [FiniteDimensional k M] [FiniteDimensional k N] (Q : QuadraticForm k M)
    (Q' : QuadraticForm k N) : sigPos (Q.prod Q') = sigPos Q + sigPos Q' := by
  have : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  obtain ⟨w, h⟩ := Q.equivalent_weightedSumSquares
  obtain ⟨w', h'⟩ := Q'.equivalent_weightedSumSquares
  rw [sigPos_of_equiv_weightedSumSquares h, sigPos_of_equiv_weightedSumSquares h',
    sigPos_of_equiv_weightedSumSquares ((h.prod h').trans (equivalent_weightedSumSquares_sum w w'))]
  have e : {i | 0 < Sum.elim w w' i} = Sum.inl '' {i | 0 < w i} ∪ Sum.inr '' {i | 0 < w' i} := by
    ext (i | i) <;> simp
  rw [e, Set.ncard_union_eq Set.disjoint_image_inl_image_inr, Set.ncard_image_of_injective _
    Sum.inl_injective, Set.ncard_image_of_injective _ Sum.inr_injective]

/-- The negative index of an orthogonal sum. -/
theorem sigNeg_prod [FiniteDimensional k M] [FiniteDimensional k N] (Q : QuadraticForm k M)
    (Q' : QuadraticForm k N) : sigNeg (Q.prod Q') = sigNeg Q + sigNeg Q' := by
  rw [← sigPos_neg, ← sigPos_neg, ← sigPos_neg, ← sigPos_prod]
  congr 1
  ext x
  simp [add_comm]

/-- An isotropic subspace of a nondegenerate form has at most half the dimension; if it has half the
dimension the indices agree. -/
theorem two_mul_finrank_le_of_isotropic [FiniteDimensional k M] {Q : QuadraticForm k M}
    (hQ : Q.radical = ⊥) {P : Submodule k M} (hP : ∀ x ∈ P, Q x = 0) :
    2 * finrank k P ≤ finrank k M ∧ (2 * finrank k P = finrank k M → sigPos Q = sigNeg Q) := by
  have h1 := sigPos_add_finrank_le_of_nonpos (Q := Q) fun x hx => (hP x hx).le
  have h2 := sigPos_add_finrank_le_of_nonpos (Q := -Q) (V := P) fun x hx => by simp [hP x hx]
  have h3 := sigPos_add_sigNeg_add_radical (Q := Q)
  rw [hQ, finrank_bot] at h3
  rw [sigPos_neg] at h2
  omega

/-- The indices of a positive definite form. -/
theorem sigPos_of_posDef [FiniteDimensional k M] {Q : QuadraticForm k M} (hQ : Q.PosDef) :
    sigPos Q = finrank k M ∧ sigNeg Q = 0 := by
  have h1 : finrank k (⊤ : Submodule k M) ≤ sigPos Q := le_sigPos_of_posDef Q fun x hx =>
    hQ _ fun h => hx (Subtype.ext h)
  have h2 := sigPos_add_sigNeg_add_radical (Q := Q)
  rw [finrank_top] at h1
  omega

/-- The indices of a form that is negative definite on a subspace. -/
theorem sigPos_restrict_of_neg [FiniteDimensional k M] {Q : QuadraticForm k M} {P : Submodule k M}
    (h : ∀ x ∈ P, x ≠ 0 → Q x < 0) :
    sigPos (M := P) (Q.restrict P) = 0 ∧ sigNeg (M := P) (Q.restrict P) = finrank k P := by
  have h1 : QuadraticMap.PosDef (-Q.restrict P) := fun x hx =>
    neg_pos.2 (h x x.2 fun h => hx (Subtype.ext h))
  have h2 := sigPos_of_posDef (M := P) h1
  rw [sigPos_neg (M := P), sigNeg_neg (M := P)] at h2
  exact h2.symm

end Published2.AlgebraicConcordance
