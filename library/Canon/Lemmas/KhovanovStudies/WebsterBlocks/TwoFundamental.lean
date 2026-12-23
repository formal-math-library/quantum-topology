/-
The blocks of the tensor square of the two-dimensional representation of sl₂.
-/
import Canon.Lemmas.KhovanovStudies.WebsterBlocks.Support
import Canon.Lemmas.KhovanovStudies.WebsterBlocks.TwoFundamentalMatrix
import Canon.Lemmas.KLR.OneBlackStrand

/-!
# The three blocks for two red strands of weight one

For one letter and two red strands of weight one the non-zero blocks are those with no, one and
two black strands, the weights `2ω`, `0` and `-2ω` of the tensor square of the two-dimensional
representation of `sl₂`. They are the ground ring, an algebra of rank five and the matrices of
size three, so `𝒱^{(ω,ω)}` is the product of three blocks.

## Main results

* `KhovanovStudies.WebsterBlocks.finrank_two_fundamental`: the ranks `1`, `5` and `9`.
* `KhovanovStudies.WebsterBlocks.setOf_nontrivial_two_fundamental`: the three non-zero blocks.
* `KhovanovStudies.WebsterBlocks.isEquivalence_restrict_two_fundamental`: `𝒱^{(ω,ω)}` is carried by
  them.
-/

universe u v

open CategoryTheory

noncomputable section

namespace KhovanovStudies.WebsterBlocks

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} [Subsingleton I] {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (i : I) {lam : Fin 2 → I → ℕ}
  (hlam : ∀ m j, lam m j = 1)

include hlam in
/-- **The ranks of the three blocks are `1`, `5` and `9`.** -/
theorem finrank_two_fundamental :
    Module.finrank k (TensorProductAlgebra Q lam (0 : Multiset I)) = 1 ∧
      Module.finrank k (TensorProductAlgebra Q lam ({i} : Multiset I)) = 5 ∧
      Module.finrank k (TensorProductAlgebra Q lam ({i, i} : Multiset I)) = 9 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← (AlgEquiv.ofBijective (Algebra.ofId k (TensorProductAlgebra Q lam (0 : Multiset I)))
      (TensorProductAlgebra.algebraMap_zero_bijective Q lam)).toLinearEquiv.finrank_eq,
      Module.finrank_self]
  · refine (TensorProductAlgebra.free_and_finrank_oneBlack Q lam i).2.trans ?_
    have e0 : TensorProductAlgebra.lamSum lam i 0 = 0 := TensorProductAlgebra.lamSum_zero lam i
    have e1 : TensorProductAlgebra.lamSum lam i 1 = 1 := by
      rw [TensorProductAlgebra.lamSum_succ lam i (p := 0) (by decide), e0, zero_add]
      exact hlam 0 i
    have e2 : TensorProductAlgebra.lamSum lam i 2 = 2 := by
      rw [TensorProductAlgebra.lamSum_succ lam i (p := 1) (by decide), e1]
      exact congrArg (1 + ·) (hlam 1 i)
    simp [Fin.sum_univ_three, e0, e1, e2]
  · have hc : Multiset.card ({i, i} : Multiset I) = 2 := by simp
    rw [(TwoTwo.equivMatrix Q hc hlam).toLinearEquiv.finrank_eq, Module.finrank_matrix,
      Fintype.card_fin, Module.finrank_self]

include hlam in
/-- **For `sl₂` and two red strands of weight one the non-zero blocks are three.** -/
theorem setOf_nontrivial_two_fundamental :
    {ν : Multiset I | Nontrivial (TensorProductAlgebra Q lam ν)} = {0, {i}, {i, i}} := by
  obtain ⟨h0, h1, h2⟩ := finrank_two_fundamental Q i hlam
  ext ν
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h => ?_, ?_⟩
  · rcases Nat.lt_or_ge (Multiset.card ν) 3 with h3 | h3
    · obtain e | e | e :
          Multiset.card ν = 0 ∨ Multiset.card ν = 1 ∨ Multiset.card ν = 2 := by omega
      · exact .inl (Multiset.card_eq_zero.1 e)
      · obtain ⟨j, rfl⟩ := Multiset.card_eq_one.1 e
        exact .inr (.inl (by rw [Subsingleton.elim j i]))
      · obtain ⟨j, j', rfl⟩ := Multiset.card_eq_two.1 e
        exact .inr (.inr (by rw [Subsingleton.elim j i, Subsingleton.elim j' i]))
    · have := subsingleton_of_three_le_card Q hlam h3
      exact absurd h (not_nontrivial _)
  · rintro (rfl | rfl | rfl) <;> refine Module.nontrivial_of_finrank_pos (R := k) ?_
    · rw [h0]; exact one_pos
    · rw [h1]; norm_num
    · rw [h2]; norm_num

include hlam in
/-- **`𝒱^{(ω,ω)}` for `sl₂` is the product of three blocks.** -/
theorem isEquivalence_restrict_two_fundamental (C : CartanDatum I) (D : ℕ)
    [Fact (IsParameterPolynomials C Q)] :
    (restrict C Q D lam {0, {i}, {i, i}}).IsEquivalence := by
  refine isEquivalence_restrict fun ν hν => ?_
  rw [← setOf_nontrivial_two_fundamental Q i hlam] at hν
  exact not_nontrivial_iff_subsingleton.1 hν

end KhovanovStudies.WebsterBlocks

end
