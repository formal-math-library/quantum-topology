/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Bordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Embedding

/-!
# Coloured upright graphs glued along a coloured surface

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightCobordism.Gluing`: an upright graph between marked surfaces is
  glued from two.
* `FurtherTheorems.GraphHQFT.UprightBordism.Gluing`: a coloured upright graph between coloured surfaces
  is glued from two.
-/

open Set Function CategoryTheory TensorCat

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N L : LabelledSurface S φ}

/-- **An upright graph between marked surfaces is glued from two** along the surface `N`. -/
structure UprightCobordism.Gluing (P₀ : UprightCobordism M N) (P₁ : UprightCobordism N L)
    (P : UprightCobordism M L) where
  /-- The first graph in the glued one. -/
  left : P₀.graph.Embedding P.graph
  /-- The second graph in the glued one. -/
  right : P₁.graph.Embedding P.graph
  isGlued : left.IsGlued right
  left_inl : ∀ m, left.map (P₀.place (.inl m)) = P.place (.inl m)
  right_inr : ∀ l, right.map (P₁.place (.inr l)) = P.place (.inr l)
  left_inr : ∀ n, left.map (P₀.place (.inr n)) = right.map (P₁.place (.inl n))
  map_left : UprightGraph.Refinement.Agree left.map P.map P₀.map
  map_right : UprightGraph.Refinement.Agree right.map P.map P₁.map

/-- **A coloured upright graph between coloured surfaces is glued from two** along the surface `N`.
The isomorphisms of the colours agree with those at the marked points; where an arc passes through
`N`, its colour is isomorphic to that of the marked point, and this isomorphism is the one on both
sides. -/
structure UprightBordism.Gluing (P₀ : UprightBordism M N) (P₁ : UprightBordism N L)
    (P : UprightBordism M L) extends UprightCobordism.Gluing P₀.toUprightCobordism
      P₁.toUprightCobordism P.toUprightCobordism where
  /-- The colouring of the first graph. -/
  isoLeft : left.ColouringIso map_left P.colouring P₀.colouring
  /-- The colouring of the second graph. -/
  isoRight : right.ColouringIso map_right P.colouring P₁.colouring
  colour_inl : ∀ a (hr : left.arc (P₀.arcAt (.inl a)) = P.arcAt (.inl a)) h,
    S.action.compIso h (P.colourIso (.inl a)) (left.arcIso map_left isoLeft.iso hr) =
      P₀.colourIso (.inl a)
  colour_inr : ∀ a (hr : right.arc (P₁.arcAt (.inr a)) = P.arcAt (.inr a)) h,
    S.action.compIso h (P.colourIso (.inr a)) (right.arcIso map_right isoRight.iso hr) =
      P₁.colourIso (.inr a)
  colour_seam : ∀ a (hr : right.arc (P₁.arcAt (.inl a)) = left.arc (P₀.arcAt (.inr a))) b h₀ h₁,
    ∃ f : N.colour a ≅ (S.action.F b).obj (P.colouring.colour (left.arc (P₀.arcAt (.inr a)))),
      S.action.compIso h₀ f (isoLeft.iso _) = P₀.colourIso (.inr a) ∧
        S.action.compIso h₁ f (right.arcIso map_right isoRight.iso hr) = P₁.colourIso (.inl a)

end FurtherTheorems.GraphHQFT

end
