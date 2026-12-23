/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.CStarAlgebra.NormingRepresentation
import Canon.Lemmas.FurtherNotions.CrossedProduct.Existence
import Canon.Lemmas.FurtherNotions.CrossedProduct.UnitalAlgebra

/-!
# The crossed product with a unital algebra

A compact group that acts on a `C^*`-algebra with a unit has a crossed product with it, because the
representations on Hilbert spaces separate the elements.  Its `K_0` is the equivariant `K_0` of the
algebra, by the theorem of Green and Julg.

## Main results

* `FurtherNotions.CrossedProduct.exists_isCrossedProduct_of_unital`: the crossed product exists, and its
  `K_0` is the equivariant `K_0`.
-/

open KTheory KTheory.AlgAction

universe u v

namespace FurtherNotions.CrossedProduct

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {A : Type u} [CStarAlgebra A] {α : AlgAction G A}
  {β : G →* (A →ₐ[ℂ] A)}

/-- **The theorem of Green and Julg**, with the crossed product: a compact group that acts on a
`C^*`-algebra with a unit has a crossed product with it, and the `K_0` of the crossed product is the
equivariant `K_0` of the algebra. -/
theorem exists_isCrossedProduct_of_unital (h : ∀ g a, α.toFun g a = β g a)
    (hβ : ∀ g a, β g (star a) = star (β g a)) :
    ∃ (B : Type max u v) (_ : NonUnitalCStarAlgebra B) (j : C(G, A) →L[ℂ] B),
      IsCrossedProduct α j ∧ Nonempty ((trivialAction B).k0 ≃+ equivariantK0 β) := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  have hrep (a : A) : ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (π : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)), π a = 0 → a = 0 := by
    cases subsingleton_or_nontrivial A
    · exact ⟨PUnit, inferInstance, inferInstance, inferInstance, 0, fun _ => Subsingleton.elim _ _⟩
    · obtain ⟨K, _, _, _, π, hπ⟩ := CStarAlgebra.exists_representation_norm_eq a
      exact ⟨K, _, _, ‹_›, (π : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)), fun h0 => norm_eq_zero.1
        (hπ.symm.trans (norm_eq_zero.2 h0))⟩
  choose K hK₁ hK₂ hK₃ π hπ using hrep
  obtain ⟨B, _, j, hj⟩ := exists_isCrossedProduct (α := α) (fun g a => by rw [h, h, hβ]) π
    fun a ha => hπ a (ha a)
  exact ⟨B, _, j, hj, hj.nonempty_k0_addEquiv_equivariantK0 h hβ⟩

end FurtherNotions.CrossedProduct
