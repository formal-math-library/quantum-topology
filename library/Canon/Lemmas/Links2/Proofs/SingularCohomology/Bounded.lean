/-
Bounded cochains relative to a subset: the condition of the proofs is the official one.
-/
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.SingularHomology.Bounded.Cochain
import Canon.Published2.BoundedCochain

/-!
# Bounded cochains of a pair of spaces

A real singular cochain in the sense of `SingularSubdivision.IsBoundedRel` is a function on the
continuous maps from the standard simplex.  It satisfies this condition exactly when the same
function on the singular simplices of Mathlib's singular set belongs to the bounded cochains
`Published2.BoundedCochain.cochains` of the pair.

## Main statement

* `Published2.Links.SingularCohomology.isBoundedRel_iff`
-/

open AlgebraicTopology Simplicial Opposite

namespace Published2.Links.SingularCohomology

/-- A real singular cochain is bounded and vanishes on the simplices in a subset `A` exactly when it
is a bounded cochain of the pair of the space and `A`. -/
theorem isBoundedRel_iff {X : Type*} [TopologicalSpace X] {n : ℕ} (A : Set X)
    (f : C(stdSimplex ℝ (Fin (n + 1)), X) → ℝ) :
    SingularSubdivision.IsBoundedRel A f ↔
      (fun σ => f (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) σ)) ∈
        BoundedCochain.cochains X A n := by
  refine ⟨fun ⟨⟨c, hc⟩, h⟩ => ⟨mem_relativeCochains_iff_forall.2 fun σ hσ =>
    h _ (Set.range_subset_iff.2 hσ), c, fun σ => hc _⟩, fun ⟨h, c, hc⟩ => ⟨⟨c, fun σ => ?_⟩,
      fun σ hσ => ?_⟩⟩
  · obtain ⟨σ, rfl⟩ := (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).surjective σ
    exact hc σ
  · obtain ⟨σ, rfl⟩ := (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).surjective σ
    exact mem_relativeCochains_iff_forall.1 h σ (Set.range_subset_iff.1 hσ)

end Published2.Links.SingularCohomology
