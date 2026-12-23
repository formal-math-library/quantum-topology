import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Sums of commuting idempotents

The eigenspaces of minus the sum of finitely many commuting idempotent endomorphisms.

## Main results

* `FurtherTheorems.GaloisConjugates.eigenspace_neg_sum`: they are spanned by the joint eigenspaces of
  the members with the eigenvalue in question.
* `FurtherTheorems.GaloisConjugates.isSemisimple_sum`: such a sum is semisimple.
-/

open Module.End

namespace FurtherTheorems.GaloisConjugates

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] {B : ι → Module.End K V}

/-- A sum of commuting idempotents of a finite-dimensional space is semisimple. -/
theorem isSemisimple_sum [PerfectField K] [FiniteDimensional K V]
    (hid : ∀ p, IsIdempotentElem (B p)) (hcomm : ∀ p q, Commute (B p) (B q)) (s : Finset ι) :
    (∑ p ∈ s, B p).IsSemisimple := by
  classical
  have hsep : (Polynomial.X ^ 2 - Polynomial.X : Polynomial K).Separable :=
    ⟨-4, 2 * Polynomial.X - 1, by simp; ring⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.sum_insert hp]
    refine IsSemisimple.add_of_commute (Commute.sum_right _ _ _ fun q _ => hcomm p q)
      (isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree ?_) ih
    rw [map_sub, map_pow, Polynomial.aeval_X, sq, hid p, sub_self]

variable [Fintype ι] [DecidableEq ι]

open scoped IsMulCommutative in
/-- The vectors on which the members `B p` of a family of commuting idempotents are zero for `p ∈ S`
and the identity for the others, for all sets `S` of given size, span an eigenspace of `-∑ B p`. -/
theorem eigenspace_neg_sum (hid : ∀ p, IsIdempotentElem (B p)) (hcomm : ∀ p q, Commute (B p) (B q))
    (μ : K) :
    eigenspace (-∑ p, B p) μ = ⨆ S ∈ {S : Finset ι | μ = -(Fintype.card ι : K) + S.card},
      ⨅ p, eigenspace (B p) (if p ∈ S then 0 else 1) := by
  have hjoint : ∀ (S : Finset ι) (v : V), (∀ p, B p v = (if p ∈ S then (0 : K) else 1) • v) →
      (-∑ p, B p) v = (-(Fintype.card ι : K) + S.card) • v := by
    intro S v hv
    have h := Finset.card_compl_add_card S
    rw [LinearMap.neg_apply, LinearMap.sum_apply, Finset.sum_congr rfl fun p _ => hv p,
      ← Finset.sum_smul, ← neg_smul, Finset.sum_ite, Finset.sum_const_zero, zero_add,
      Finset.sum_const, nsmul_one, ← h]
    congr 1
    push_cast
    rw [show Finset.univ.filter (fun p => p ∉ S) = Sᶜ by ext; simp]
    ring
  refine le_antisymm (fun v hv => ?_) (iSup₂_le fun S hS v hv => ?_)
  · have : IsMulCommutative (Algebra.adjoin K (Set.range B)) :=
      Algebra.isMulCommutative_adjoin K (by
        rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
        exact (hcomm p q).eq)
    let b (p : ι) : Algebra.adjoin K (Set.range B) := ⟨B p, Algebra.subset_adjoin ⟨p, rfl⟩⟩
    let e (S : Finset ι) : Algebra.adjoin K (Set.range B) := (∏ p ∈ S, (1 - b p)) * ∏ p ∈ Sᶜ, b p
    have hb : ∀ p, b p * b p = b p := fun p => Subtype.ext (hid p)
    have hsum : ∑ S, e S = 1 := by
      have h := Finset.prod_add (fun p => 1 - b p) b Finset.univ
      simp only [sub_add_cancel, Finset.prod_const_one, Finset.powerset_univ] at h
      exact h.symm
    have he : ∀ S q, b q * e S = (if q ∈ S then (0 : K) else 1) • e S := by
      intro S q
      by_cases hq : q ∈ S
      · rw [if_pos hq, zero_smul, ← mul_assoc, ← Finset.mul_prod_erase S _ hq, ← mul_assoc,
          mul_sub, mul_one, hb, sub_self, zero_mul, zero_mul]
      · rw [if_neg hq, one_smul, mul_left_comm, ← Finset.mul_prod_erase Sᶜ _
          (Finset.mem_compl.2 hq), ← mul_assoc (b q), hb, Finset.mul_prod_erase Sᶜ _
          (Finset.mem_compl.2 hq)]
    have hev : ∀ S p, B p ((e S).1 v) = (if p ∈ S then (0 : K) else 1) • (e S).1 v := fun S p =>
      congrArg (fun x : Algebra.adjoin K (Set.range B) => x.1 v) (he S p)
    have hH : ∀ S, (-∑ p, B p) ((e S).1 v) = μ • (e S).1 v := by
      intro S
      have hc : (-∑ p, b p) * e S = e S * (-∑ p, b p) := mul_comm _ _
      have h := congrArg (fun x : Algebra.adjoin K (Set.range B) => x.1 v) hc
      have hval : (-∑ p, b p : Algebra.adjoin K (Set.range B)).1 = -∑ p, B p := by simp [b]
      simp only [MulMemClass.coe_mul, hval, Module.End.mul_apply] at h
      rw [h, mem_eigenspace_iff.1 hv, map_smul]
    have hv1 : v = ∑ S, (e S).1 v := by
      have h := congrArg (fun x : Algebra.adjoin K (Set.range B) => x.1 v) hsum
      simpa using h.symm
    rw [hv1]
    refine Submodule.sum_mem _ fun S _ => ?_
    by_cases hS : μ = -(Fintype.card ι : K) + S.card
    · refine Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem hS ?_)
      exact (Submodule.mem_iInf _).2 fun p => mem_eigenspace_iff.2 (hev S p)
    · have h := (hH S).symm.trans (hjoint S _ (hev S))
      rw [← sub_eq_zero, ← sub_smul] at h
      rw [(smul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hS)]
      exact zero_mem _
  · rw [mem_eigenspace_iff,
      hjoint S v fun p => mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hv p),
      ← show μ = _ from hS]

end FurtherTheorems.GaloisConjugates
