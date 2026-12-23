import Canon.AlgebraicTopology.Manifold.PoincareDuality
import Canon.Models.LocalHomologyLimit

/-!
# Inclusions of pairs

For subsets `A ⊆ B` of a space `X` the proofs use the inclusion of pairs `(X, A) → (X, B)` as a
morphism of Mathlib's category of pairs, which are embeddings. The official version is a morphism
of arrows. Forgetting that the maps are embeddings takes one to the other.
-/

universe u

open CategoryTheory

namespace Published2.Links.TopPair

variable {X : TopCat.{u}} {A B : Set X}

/-- **The inclusion of pairs `(X, A) → (X, B)` of the proofs is the official one**, read as a map of
arrows. -/
theorem forget_map_pairIncl (h : A ⊆ B) :
    (MorphismProperty.Arrow.forget TopCat.isEmbedding ⊤ ⊤).map (LocalHomologyLimit.pairIncl h) =
      TopCat.pairRestrict X h :=
  rfl

/-- A morphism of pairs `(X, A) → (X, B)` is the inclusion of the proofs exactly if it is the
official one as a map of arrows. -/
theorem eq_pairIncl_iff (h : A ⊆ B) (f : TopPair.ofSubset A ⟶ TopPair.ofSubset B) :
    f = LocalHomologyLimit.pairIncl h ↔
      (MorphismProperty.Arrow.forget TopCat.isEmbedding ⊤ ⊤).map f = TopCat.pairRestrict X h :=
  ⟨fun e => e ▸ rfl, fun e => (MorphismProperty.Arrow.forget _ _ _).map_injective e⟩

end Published2.Links.TopPair
