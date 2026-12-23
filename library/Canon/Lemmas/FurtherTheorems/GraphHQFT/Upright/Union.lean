/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Bordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Embedding

/-!
# Disjoint unions of coloured upright graphs

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightBordism.Part`: a coloured upright graph between coloured surfaces
  lies on some components of the manifold of another one.
* `FurtherTheorems.GraphHQFT.UprightBordism.Union`: a coloured upright graph is the disjoint union of
  two.
-/

open Set Function CategoryTheory TensorCat
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightBordism

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G}
  {M M' N N' L L' : LabelledSurface S φ}

/-- **A coloured upright graph on some components** of the manifold of another one, with the parts
`i` and `i'` of its surfaces.  The isomorphisms of the colours agree with those at the marked
points. -/
structure Part (P : UprightBordism M M') (Q : UprightBordism L L') (i : M.M → L.M)
    (i' : M'.M → L'.M) where
  /-- The embedding. -/
  embedding : P.graph.Embedding Q.graph
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ embedding.map
  isPreserving : P.space.orientation.IsPreserving Q.space.orientation embedding.map
  map_arc : ∀ r, ∀ p ∈ box, embedding.map (P.graph.arc r p) = Q.graph.arc (embedding.arc r) p
  place_eq : ∀ m, embedding.map (P.place m) = Q.place (m.map i i')
  agree : UprightGraph.Refinement.Agree embedding.map Q.map P.map
  /-- The isomorphisms of the colours. -/
  colouringIso : embedding.ColouringIso agree Q.colouring P.colouring
  compIso_colourIso : ∀ a b, markTile b (1 / 2, 0) = (markTile a (1 / 2, 0)).map i i' →
    ∀ (hr : embedding.arc (P.arcAt a) = Q.arcAt b) (e : markColour b = markColour a) h,
      S.action.compIso h (Q.colourIso b) (embedding.arcIso agree colouringIso.iso hr) =
        eqToIso e ≪≫ P.colourIso a

/-- **A coloured upright graph is the disjoint union of two**, with the disjoint unions `D` and `D'`
of their surfaces. -/
structure Union (P₀ : UprightBordism M M') (P₁ : UprightBordism N N') (P : UprightBordism L L')
    (D : M.DisjointUnion N L) (D' : M'.DisjointUnion N' L') where
  /-- The first graph. -/
  left : P₀.Part P D.i D'.i
  /-- The second graph. -/
  right : P₁.Part P D.j D'.j
  isCompl_range : IsCompl (range left.embedding.map) (range right.embedding.map)
  surjective_arc : Surjective (Sum.elim left.embedding.arc right.embedding.arc)
  surjective_coupon : Surjective (Sum.elim left.embedding.coupon right.embedding.coupon)

end FurtherTheorems.GraphHQFT.UprightBordism

end
