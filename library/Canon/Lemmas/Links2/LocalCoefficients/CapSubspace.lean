import Canon.Lemmas.Links2.LocalCoefficients.CapBoundary
import Canon.Published2.LocalCoefficients.RelativeCohomology
import Canon.Published2.LocalCoefficients.Subspace

/-!
# The cap product with local coefficients and the chains of a subspace

The cap product of a chain of a subspace lies in the subspace, and it is zero if the cochain
vanishes on the simplices of the subspace.
-/

universe u v w w'

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]
  {L : LocalSystem.{u, v, w} R X} {M : LocalSystem.{u, v, w'} R X} {A : Set X} {p q n : ℕ}

/-- A cochain that vanishes on the simplices of a subspace has cap product zero with its chains. -/
theorem cap_eq_zero (h : p + q = n) {c : Cochain L q} (hc : c ∈ relativeCochains L A q)
    {z : Chain M n} (hz : z ∈ chainsIn M A n) : cap L M h c z = 0 := by
  classical
  rw [← DFinsupp.sum_single (f := z), DFinsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  rw [cap_single, hc _ ((Set.range_comp_subset_range _ σ).trans (hz σ (DFinsupp.mem_support_iff.1 hσ))),
    map_zero, TensorProduct.zero_tmul]
  exact DFinsupp.single_zero _

/-- The cap product with a chain of a subspace is a chain of the subspace. -/
theorem cap_mem_chainsIn (h : p + q = n) (c : Cochain L q) {z : Chain M n} (hz : z ∈ chainsIn M A n) :
    cap L M h c z ∈ chainsIn (tensor L M) A p := by
  classical
  rw [← DFinsupp.sum_single (f := z), DFinsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun σ hσ τ hτ => ?_
  rw [cap_single] at hτ
  by_cases e : τ = σ.comp (front h)
  · exact e ▸ (Set.range_comp_subset_range _ σ).trans (hz σ (DFinsupp.mem_support_iff.1 hσ))
  · exact absurd (DFinsupp.single_eq_of_ne e) hτ

end Published2.LocalCoefficients
