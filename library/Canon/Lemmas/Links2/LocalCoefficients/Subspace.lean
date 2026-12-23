import Canon.Lemmas.Links2.LocalCoefficients.Chains
import Canon.Published2.LocalCoefficients.Subspace

/-!
# Lemmas on the chains of a subspace and on small chains

The operators along maps of standard simplices, and with them the boundary, preserve the chains of
a subspace and the small chains.
-/

universe u v w

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] {L : LocalSystem.{u, v, w} R X}

/-- Every simplex of the image of a chain `c` under the operator along `α` is `σ ∘ α` for a simplex
`σ` of `c`. -/
theorem exists_of_along_ne_zero {m n : ℕ}
    {α : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1)))} {c : Chain L n}
    {τ : C(stdSimplex ℝ (Fin (m + 1)), X)} (h : along L α c τ ≠ 0) :
    ∃ σ, c σ ≠ 0 ∧ σ.comp α = τ := by
  classical
  by_contra! h'
  refine h ?_
  rw [← DFinsupp.sum_single (f := c), DFinsupp.sum, map_sum, DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  rw [along_single, DFinsupp.single_eq_of_ne (h' σ (DFinsupp.mem_support_iff.1 hσ)).symm]

/-- The operators along maps of standard simplices preserve the chains of a subspace. -/
theorem along_mem_chainsIn {A : Set X} {m n : ℕ}
    (α : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1)))) {c : Chain L n}
    (hc : c ∈ chainsIn L A n) : along L α c ∈ chainsIn L A m := fun τ h => by
  obtain ⟨σ, hσ, rfl⟩ := exists_of_along_ne_zero h
  exact (Set.range_comp_subset_range α σ).trans (hc σ hσ)

/-- The operators along maps of standard simplices preserve the small chains. -/
theorem along_mem_smallChains {ι : Type*} {U : ι → Set X} {m n : ℕ}
    (α : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1)))) {c : Chain L n}
    (hc : c ∈ smallChains L U n) : along L α c ∈ smallChains L U m := fun τ h => by
  obtain ⟨σ, hσ, rfl⟩ := exists_of_along_ne_zero h
  obtain ⟨i, hi⟩ := hc σ hσ
  exact ⟨i, (Set.range_comp_subset_range α σ).trans hi⟩

/-- The chains of a subspace form a subcomplex. -/
theorem boundary_mem_chainsIn {A : Set X} {n : ℕ} {c : Chain L (n + 1)}
    (hc : c ∈ chainsIn L A (n + 1)) : boundary L n c ∈ chainsIn L A n := by
  rw [boundary_apply]
  exact Submodule.sum_mem _ fun i _ => zsmul_mem (along_mem_chainsIn _ hc) _

/-- The small chains form a subcomplex. -/
theorem boundary_mem_smallChains {ι : Type*} {U : ι → Set X} {n : ℕ} {c : Chain L (n + 1)}
    (hc : c ∈ smallChains L U (n + 1)) : boundary L n c ∈ smallChains L U n := by
  rw [boundary_apply]
  exact Submodule.sum_mem _ fun i _ => zsmul_mem (along_mem_smallChains _ hc) _

end Published2.LocalCoefficients
