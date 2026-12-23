/-
The notions of a supertrace agree.
-/
import Canon.LieSuper.Supertrace
import Canon.Other.Proofs.FiniteType.LieWeightSystem.Superalgebra
import Canon.RingTheory.Frobenius.Basic

/-!
# Supertraces in the two parts of the library

The supertrace of an endomorphism is the trace of its composite with the parity operator.  The
proofs take a super vector space as a pair of complementary subspaces; the official notions take
complementary submodules, or a decomposition into an even and an odd part.

## Main results

* `Published2.Links.SuperLie.supertrace_eq_superTrace`: the supertrace of the proofs is
  `LinearMap.superTrace`, for every decomposition into the two parts.
* `Published2.Links.SuperLie.isInternal_part`: every super vector space of the proofs has such a
  decomposition.
* `Published2.Links.SuperLie.superTrace_eq_supertrace`: the two official supertraces agree over
  every commutative ring.
-/

noncomputable section

namespace Published2.Links.SuperLie

section CommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱] (h : IsCompl (𝒱 0) (𝒱 1))

/-- The parity operator of a super vector space, defined with a decomposition into the two parts,
is the one defined with the projections onto the two complementary parts. -/
theorem parityInvolution_eq : LinearMap.parityInvolution 𝒱 = LieSuper.parityOperator 𝒱 h := by
  have key : ∀ v, LinearMap.parityInvolution 𝒱 v =
    (DirectSum.decompose 𝒱 v 0 : V) - DirectSum.decompose 𝒱 v 1 := fun _ => rfl
  refine LinearMap.ext fun x => ?_
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 (h.sup_eq_top ▸ Submodule.mem_top (x := x))
  rw [map_add, map_add, key, key, DirectSum.decompose_of_mem_same _ hu,
    DirectSum.decompose_of_mem_ne _ hu zero_ne_one, DirectSum.decompose_of_mem_same _ hv,
    DirectSum.decompose_of_mem_ne _ hv one_ne_zero]
  simp only [LieSuper.parityOperator, LinearMap.sub_apply,
    Submodule.projection_apply_of_mem_left h hu, Submodule.projection_apply_of_mem_left h.symm hv,
    Submodule.projection_apply_of_mem_right h hv, Submodule.projection_apply_of_mem_right h.symm hu]

/-- The supertrace of a module decomposed into an even and an odd part is the supertrace defined
with two complementary submodules. -/
theorem superTrace_eq_supertrace : LinearMap.superTrace 𝒱 = LieSuper.supertrace 𝒱 h := by
  rw [LinearMap.superTrace, parityInvolution_eq 𝒱 h]
  rfl

end CommRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (G : Canon.FiniteType.SuperGrading K V)

/-- The even and the odd part of a super vector space decompose it. -/
theorem isInternal_part : DirectSum.IsInternal G.part :=
  (DirectSum.isInternal_submodule_iff_isCompl G.part zero_ne_one
    (Set.eq_univ_of_forall (by decide)).symm).2 G.isCompl

/-- **Supertraces agree.**  The supertrace of the proofs, of a super vector space of finite
dimension, is the official supertrace `LinearMap.superTrace` for its decomposition into the even
and the odd part. -/
theorem supertrace_eq_superTrace [FiniteDimensional K V] [DirectSum.Decomposition G.part] :
    G.supertrace = LinearMap.superTrace G.part :=
  (superTrace_eq_supertrace G.part G.isCompl).symm

end Published2.Links.SuperLie

end
