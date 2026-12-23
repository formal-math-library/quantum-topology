/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Components in an independent family of subspaces

For an independent family of subspaces with sum the whole space, the components of a vector are
linear maps, natural in maps of such families.  An endomorphism of which every vector is killed by
a non-zero polynomial has, over an algebraically closed field, such a family in its generalised
eigenspaces.

## Main definitions

* `component hP htop i`: the component with index `i`.

## Main results

* `iSup_maxGenEigenspace_of_forall_aeval`: the generalised eigenspaces.
-/

noncomputable section

namespace FurtherTheory.GinzburgKazhdan.Generation

section

variable {K M M' ι : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M']
  {P : ι → Submodule K M} {P' : ι → Submodule K M'}

theorem isCompl_iSup_ne (hP : iSupIndep P) (htop : ⨆ i, P i = ⊤) (i : ι) :
    IsCompl (P i) (⨆ (j) (_ : j ≠ i), P j) := by
  refine ⟨hP i, codisjoint_iff_le_sup.2 ?_⟩
  rw [← htop]
  refine iSup_le fun j => ?_
  by_cases hj : j = i
  · rw [hj]; exact le_sup_left
  · exact le_sup_of_le_right (le_iSup₂_of_le j hj le_rfl)

/-- The component with index `i`. -/
def component (hP : iSupIndep P) (htop : ⨆ i, P i = ⊤) (i : ι) : Module.End K M :=
  (P i).subtype ∘ₗ (P i).projectionOnto _ (isCompl_iSup_ne hP htop i)

variable (hP : iSupIndep P) (htop : ⨆ i, P i = ⊤)

theorem component_mem (i : ι) (x : M) : component hP htop i x ∈ P i := Submodule.coe_mem _

theorem component_of_mem {i : ι} {x : M} (hx : x ∈ P i) : component hP htop i x = x :=
  congrArg Subtype.val
    (Submodule.projectionOnto_apply_left (isCompl_iSup_ne hP htop i) (⟨x, hx⟩ : P i))

theorem component_of_mem_iSup {i : ι} {x : M} (hx : x ∈ ⨆ (j) (_ : j ≠ i), P j) :
    component hP htop i x = 0 :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_right (isCompl_iSup_ne hP htop i) hx)

theorem component_of_mem_of_ne {i j : ι} (hij : j ≠ i) {x : M} (hx : x ∈ P j) :
    component hP htop i x = 0 :=
  component_of_mem_iSup hP htop (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hij hx))

/-- Components are natural. -/
theorem map_component (hP' : iSupIndep P') (htop' : ⨆ i, P' i = ⊤) {f : M →ₗ[K] M'}
    (hf : ∀ i, ∀ x ∈ P i, f x ∈ P' i) (i : ι) (x : M) :
    f (component hP htop i x) = component hP' htop' i (f x) := by
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1
    ((isCompl_iSup_ne hP htop i).sup_eq_top ▸ Submodule.mem_top : x ∈ P i ⊔ _)
  have hfq : f q ∈ ⨆ (j) (_ : j ≠ i), P' j := by
    have h : (⨆ (j) (_ : j ≠ i), P j) ≤ (⨆ (j) (_ : j ≠ i), P' j).comap f :=
      iSup₂_le fun j hj x hx =>
        Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj (hf j x hx))
    exact h hq
  rw [map_add, component_of_mem hP htop hp, component_of_mem_iSup hP htop hq, add_zero, map_add,
    map_add, component_of_mem hP' htop' (hf i p hp), component_of_mem_iSup hP' htop' hfq, add_zero]

/-- A vector is the sum of its components. -/
theorem exists_finset_sum_component (x : M) :
    ∃ T : Finset ι, ∀ T', T ⊆ T' → ∑ i ∈ T', component hP htop i x = x := by
  classical
  refine Submodule.iSup_induction (motive := fun x => ∃ T : Finset ι, ∀ T', T ⊆ T' →
    ∑ i ∈ T', component hP htop i x = x) P (htop ▸ Submodule.mem_top : x ∈ ⨆ i, P i)
    (fun i x hx => ⟨{i}, fun T' hT' => ?_⟩) ⟨∅, fun T' _ => by simp⟩ ?_
  · rw [Finset.sum_eq_single i fun j _ hj => component_of_mem_of_ne hP htop hj.symm hx,
      component_of_mem hP htop hx]
    exact fun h => absurd (hT' (Finset.mem_singleton_self i)) h
  · rintro x y ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨S ∪ T, fun T' hT' => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [hS T' (Finset.union_subset_left hT'), hT T' (Finset.union_subset_right hT')]

/-- A linear map from a finite-dimensional space is a finite sum of its components. -/
theorem exists_finset_sum_component_comp [FiniteDimensional K M'] (f : M' →ₗ[K] M) :
    ∃ T : Finset ι, ∑ i ∈ T, component hP htop i ∘ₗ f = f := by
  classical
  choose T hT using fun j => exists_finset_sum_component hP htop (f (Module.finBasis K M' j))
  refine ⟨Finset.univ.biUnion T, (Module.finBasis K M').ext fun j => ?_⟩
  rw [LinearMap.sum_apply]
  exact hT j _ (Finset.subset_biUnion_of_mem T (Finset.mem_univ j))

end

open Polynomial in
/-- A linear map that intertwines two endomorphisms intertwines their polynomials. -/
theorem map_aeval_apply {K M M' : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup M']
    [Module K M'] {f : Module.End K M} {f' : Module.End K M'} {g : M →ₗ[K] M'}
    (h : ∀ x, g (f x) = f' (g x)) (p : K[X]) (x : M) : g (aeval f p x) = aeval f' p (g x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n c =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul]
    congr 1
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]

open Polynomial in
/-- If every vector is killed by a non-zero polynomial in an endomorphism, the generalised
eigenspaces of the endomorphism span. -/
theorem iSup_maxGenEigenspace_of_forall_aeval {K M : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup M] [Module K M] {f : Module.End K M}
    (h : ∀ x, ∃ p : K[X], p ≠ 0 ∧ aeval f p x = 0) : ⨆ c, f.maxGenEigenspace c = ⊤ := by
  classical
  have key : ∀ (T : Finset K) (n : K → ℕ),
      LinearMap.ker (aeval f (∏ c ∈ T, (X - C c) ^ n c)) ≤ ⨆ c, f.maxGenEigenspace c := by
    intro T n
    induction T using Finset.induction_on with
    | empty =>
      intro x hx
      rw [show x = 0 by simpa using hx]
      exact zero_mem _
    | insert c T hc ih =>
      have hcop : IsCoprime ((X - C c) ^ n c) (∏ c ∈ T, (X - C c) ^ n c) :=
        IsCoprime.prod_right fun d hd => IsCoprime.pow
          (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun h => hc (by rwa [h])).isUnit)
      rw [Finset.prod_insert hc, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime f hcop]
      refine sup_le ?_ ih
      refine le_iSup_of_le c fun x hx => (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨n c, ?_⟩
      simpa [Algebra.algebraMap_eq_smul_one] using hx
  rw [eq_top_iff]
  intro x _
  obtain ⟨p, hp, hpx⟩ := h x
  refine key p.roots.toFinset (fun c => p.roots.count c) ?_
  rw [LinearMap.mem_ker]
  have hsplit := (IsAlgClosed.splits p).eq_prod_roots
  rw [Finset.prod_multiset_map_count] at hsplit
  rw [hsplit, map_mul, aeval_C, Module.End.mul_apply, Module.algebraMap_end_apply] at hpx
  exact (smul_eq_zero.1 hpx).resolve_left (leadingCoeff_ne_zero.2 hp)

end FurtherTheory.GinzburgKazhdan.Generation
