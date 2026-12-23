/-
Spans over a subring.
-/
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Spans over a subring

Let `V` and `W` be modules over a commutative ring `K` and let `S` be a ring that acts through `K`,
for instance a subring.

## Main results

* `Submodule.exists_linearCombination_eq_of_mem_span`: an element of the span over `S` of a family
  is a combination over `K` of its members with coefficients from `S`.
* `TensorProduct.tmul_mem_of_mem_span`: a submodule over `S` of `V ⊗ W` that contains the tensors of
  the members of two subsets contains those of the elements of their spans over `S`.
-/

open scoped TensorProduct

variable {K S V : Type*} [CommRing K] [CommRing S] [Algebra S K] [AddCommGroup V] [Module K V]
  [Module S V] [IsScalarTower S K V]

/-- An element of the span over `S` of a family is a combination over `K` of its members with
coefficients from `S`. -/
theorem Submodule.exists_linearCombination_eq_of_mem_span {J : Type*} {v : J → V} {x : V}
    (hx : x ∈ Submodule.span S (Set.range v)) :
    ∃ c : J →₀ K, (∀ j, c j ∈ Set.range (algebraMap S K)) ∧
      Finsupp.linearCombination K v c = x := by
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hx
  refine ⟨c.mapRange (algebraMap S K) (map_zero _), fun j => ⟨c j, rfl⟩, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index fun j => zero_smul K (v j)]
  exact Finset.sum_congr rfl fun j _ => algebraMap_smul K (c j) (v j)

/-- A submodule over `S` of a tensor product over `K` that contains the tensors of the members of
two subsets contains those of the elements of their spans over `S`. -/
theorem TensorProduct.tmul_mem_of_mem_span {W : Type*} [AddCommGroup W] [Module K W] [Module S W]
    [IsScalarTower S K W] {A : Set V} {B : Set W} {P : Submodule S (V ⊗[K] W)}
    (hP : ∀ a ∈ A, ∀ b ∈ B, a ⊗ₜ[K] b ∈ P) {x : V} (hx : x ∈ Submodule.span S A) {y : W}
    (hy : y ∈ Submodule.span S B) : x ⊗ₜ[K] y ∈ P := by
  have h1 := Submodule.apply_mem_map₂ ((mk K V W).restrictScalars₁₂ S S) hx hy
  rw [Submodule.map₂_span_span] at h1
  refine Submodule.span_le.2 ?_ h1
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact hP a ha b hb
