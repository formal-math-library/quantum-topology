/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Mapped
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Graph

/-!
# Coloured graphs with a map off the graph

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredMappedGraph.toExactGraph`: the maps of the ends are restrictions.
* `FurtherTheorems.GraphHQFT.ExactGraph.withMap`: a map that extends those of the ends.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The coloured graph whose maps of the ends are restrictions of the given map. -/
def _root_.FurtherTheory.GraphHQFT.ColouredMappedGraph.toExactGraph (P : ColouredMappedGraph S φ) :
    ExactGraph S φ where
  toColouredXGraph := P.toColouredXGraph
  charMap₀ := P.map.comp ⟨fun m => ⟨P.space.incl₀ m.1, m.2⟩,
    (P.space.isClosedEmbedding₀.continuous.comp continuous_subtype_val).subtype_mk _⟩
  charMap₁ := P.map.comp ⟨fun m => ⟨P.space.incl₁ m.1, m.2⟩,
    (P.space.isClosedEmbedding₁.continuous.comp continuous_subtype_val).subtype_mk _⟩
  nonempty_extension := ⟨P.rep, fun _ => rfl, fun _ => rfl⟩

/-- The coloured graph `P` with a map that extends those of its ends. -/
abbrev ExactGraph.withMap (P : ExactGraph S φ) (g : P.Rep) : ColouredMappedGraph S φ :=
  P.toColouredXGraph.withMap g.1

theorem ExactGraph.toExactGraph_withMap (P : ExactGraph S φ) (g : P.Rep) :
    (P.withMap g).toExactGraph = P := by
  have key : ∀ (P : ColouredXGraph S φ) (g₀ g₀' g₁ g₁') (h h') (_ : g₀' = g₀) (_ : g₁' = g₁),
      (⟨P, g₀', g₁', h'⟩ : ExactGraph S φ) = ⟨P, g₀, g₁, h⟩ := by
    rintro P g₀ _ g₁ _ h h' rfl rfl
    rfl
  exact key P.toColouredXGraph _ _ _ _ P.nonempty_extension _ (ContinuousMap.ext g.2.1)
    (ContinuousMap.ext g.2.2)

end FurtherTheorems.GraphHQFT
