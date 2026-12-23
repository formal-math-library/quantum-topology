/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KLR.Basic
import Canon.Lemmas.Lie.FixedPointFreePair.FiniteOrder

/-!
# The grading of `R(ν)` is given by the degrees of the generators

## Main results

* `KLRAlgebra.eq_grading_iff`: it is the only grading with these degrees.
-/

universe u v

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] {c : I → I → ℤ}
  {Q : I → I → MvPolynomial (Fin 2) k} {ν : Multiset I}

/-- **The grading of `R(ν)`** is the only grading of the algebra in which the idempotents `1_i` have
degree `0`, the dots `x_{a,i}` degree `i_a · i_a` and the crossings `τ_{a,i}` degree
`-(i_a · i_{a+1})`. -/
theorem eq_grading_iff (hQ : IsHomogeneous c Q) (𝒜 : ℤ → Submodule k (KLRAlgebra Q ν)) :
    𝒜 = grading c Q ν ↔ SetLike.GradedMonoid 𝒜 ∧ DirectSum.IsInternal 𝒜 ∧
      (∀ i, idem Q i ∈ 𝒜 0) ∧ (∀ a i, dot Q a i ∈ 𝒜 (c (i a) (i a))) ∧
        ∀ a i, cross Q a i ∈ 𝒜 (-c (i (lo a)) (i (hi a))) := by
  have hint : DirectSum.IsInternal (grading c Q ν) :=
    letI := gradedAlgebra (ν := ν) hQ
    DirectSum.Decomposition.isInternal _
  constructor
  · rintro rfl
    exact ⟨inferInstance, hint, idem_mem_grading c Q ν, dot_mem_grading c Q ν,
      cross_mem_grading c Q ν⟩
  · rintro ⟨_, h𝒜, hi, hd, hc⟩
    refine (funext (Submodule.eq_of_le_of_iSupIndep (fun d => Submodule.span_le.2 ?_)
      hint.submodule_iSup_eq_top h𝒜.submodule_iSupIndep)).symm
    rintro _ ⟨l, rfl, rfl⟩
    refine SetLike.list_prod_map_mem_graded l _ _ fun g _ => ?_
    rcases g with i | ⟨a, i⟩ | ⟨a, i⟩
    exacts [hi i, hd a i, hc a i]

end KLRAlgebra
