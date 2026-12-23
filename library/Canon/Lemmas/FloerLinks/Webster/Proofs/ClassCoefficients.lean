/-
Coefficients with finite support for the Euler characteristics of an object.
-/
import Canon.Lemmas.FloerLinks.Webster.Proofs.EulerSpan

/-!
# Coefficients of objects

In finite type only finitely many blocks of `T^λ` have a nonzero Grothendieck group, as a finite
family spans all of them. So the Euler characteristics of an object of the product of the blocks
are those of a combination of the triples with finitely many nonzero blocks.

## Main results

* `FloerLinks.Webster.exists_finite_forall_plainK0_eq_zero`
* `FloerLinks.Webster.exists_eulerSeries_eq_finite_sum_gram`
-/

noncomputable section

universe u v

open scoped DirectSum LaurentPolynomial
open CategoryTheory

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ}

variable (Q ls) in
/-- Only finitely many blocks have a nonzero Grothendieck group. -/
theorem exists_finite_forall_plainK0_eq_zero (hC : C.IsFiniteType) :
    ∃ S : Set (Multiset I), S.Finite ∧
      ∀ ν ∉ S, ∀ y : KTheory.GradedK0 (plainGrading C Q ls ν), y = 0 := by
  classical
  obtain ⟨B, hB⟩ := TensorProductAlgebra.K0.exists_isEulerForm C.pairing (fun i => (C.d i : ℤ)) Q
    ls fun _ =>
      TensorProductAlgebra.finite_of_parameters (Fact.out : IsParameterPolynomials C Q) _ _
  obtain ⟨J, _, _, x, hspan, -⟩ := exists_unimodular_family hC hB
  refine ⟨⋃ j, (↑(DFinsupp.support (x j)) : Set (Multiset I)),
    Set.finite_iUnion fun j => Finset.finite_toSet _, fun ν hν y => ?_⟩
  have hz : ∀ z ∈ Submodule.span ℤ[T;T⁻¹] (Set.range x), z ν = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact DFinsupp.notMem_support_iff.1 fun h => hν (Set.mem_iUnion.2 ⟨j, h⟩)
    | zero => rfl
    | add z w _ _ hz hw => rw [DirectSum.add_apply, hz, hw, add_zero]
    | smul p z _ hz => rw [DFinsupp.smul_apply, hz, smul_zero]
  have h := hz (DirectSum.of (fun ν => KTheory.GradedK0 (plainGrading C Q ls ν)) ν y)
    (hspan ▸ Submodule.mem_top)
  rwa [DirectSum.of_eq_same] at h

variable {D : ℕ} [NeZero D]

/-- **Coefficients of an object**: its Euler characteristics are those of a combination of the
triples with finitely many nonzero blocks. -/
theorem exists_eulerSeries_eq_finite_sum_gram (hC : C.IsFiniteType) (X : Cat C Q D ls) :
    ∃ a : ∀ ν : Multiset I, StendhalTriple ls ν → QSeries,
      {ν | ∃ t, a ν t ≠ 0}.Finite ∧
        ∀ ν s, eulerSeries s (X ν) = ∑ t, a ν t * gram C Q D ls s t := by
  classical
  obtain ⟨S, hS, hzero⟩ := exists_finite_forall_plainK0_eq_zero Q ls hC
  choose a ha using fun ν => exists_eulerSeries_eq_sum_gram hC (X ν)
  refine ⟨fun ν t => if ν ∈ S then a ν t else 0, hS.subset fun ν ⟨t, ht⟩ => ?_, fun ν s => ?_⟩
  · by_contra h
    exact ht (if_neg h)
  · by_cases h : ν ∈ S
    · simp only [if_pos h]
      exact ha ν s
    · obtain ⟨K, hK⟩ :=
        (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).surjective (X ν)
      simp only [if_neg h, zero_mul, Finset.sum_const_zero, ← hK]
      refine (k0Euler_projClass K s).symm.trans ?_
      rw [hzero ν h (TensorProductAlgebra.K0.projClass C.pairing (fun i => (C.d i : ℤ)) Q ls s),
        map_zero]

end FloerLinks.Webster

end
