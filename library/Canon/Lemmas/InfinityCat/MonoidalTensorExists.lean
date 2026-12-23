import Canon.InfinityCat.MonoidalTensor
import Canon.Lemmas.InfinityCat.SegalInverse

/-!
# Existence of the tensor product of a monoidal infinity-category

A monoidal infinity-category `p : C ⟶ N(Δᵒᵖ)` has a tensor product: the Segal condition over
`[2]` gives functors associated to the edges of the two cells of `[2]` whose product is an
equivalence, the coCartesian fibration `p` gives a functor associated to the edge of the map
`[1] → [2]` with image `{0, 2}`, and the composite of an inverse of the equivalence with this
functor is a tensor product.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {C : SSet.{u}}

/-- Every monoidal infinity-category has a tensor product: the functor of the map `[1] → [2]`
with image `{0, 2}`, composed with an inverse of the Segal equivalence over `[2]`. -/
theorem IsDeltaMonoidal.exists_isMonoidalProduct {p : C ⟶ NDelta.{u} 1}
    (h : IsDeltaMonoidal 1 p) : ∃ T, IsMonoidalProduct p T := by
  obtain ⟨F₀, F₁, D, G, h₀, h₁, hD, hη, hε⟩ :=
    h.exists_segal_inverse (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 3)))
  exact ⟨G ≫ D, h, F₀, F₁, D, G, h₀, h₁, hD, hη, hε, areNaturallyEquivalent_refl _⟩

end InfinityCat
