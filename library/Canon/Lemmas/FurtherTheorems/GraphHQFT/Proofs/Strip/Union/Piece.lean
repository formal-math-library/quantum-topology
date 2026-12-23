/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Entry
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Components.Ends

/-!
# Pieces of coloured cobordisms

Some components of the manifold of a coloured cobordism between parts of the surfaces are the
manifold of a coloured cobordism between these parts.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Piece`: some components of a coloured cobordism.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Piece.cob`: the coloured cobordism on them.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M M' L L' : ColouredSurface S φ} {U : Set L.M} {U' : Set L'.M}

/-- **Some components of a coloured cobordism** `Q`, between the parts `i` and `i'` of its
surfaces. -/
structure Piece (Q : ColouredCobordism L L') (i : M.IsoOnto L U) (i' : M'.IsoOnto L' U') where
  /-- The manifold of the components. -/
  space : HQFT.Cobordism.{0} 2
  /-- The inclusion. -/
  map : space.W → Q.space.W
  isInclusion : IsInclusion map
  /-- The incoming end. -/
  source : EndMap M.toPointedClosedManifold space false
  /-- The outgoing end. -/
  target : EndMap M'.toPointedClosedManifold space true
  map_source : ∀ m, map (source.toFun m) = Q.source.toFun (i.toFun m)
  map_target : ∀ m, map (target.toFun m) = Q.target.toFun (i'.toFun m)

/-- **The coloured cobordism on some components.** -/
def Piece.cob {Q : ColouredCobordism L L'} {i : M.IsoOnto L U} {i' : M'.IsoOnto L' U'}
    (A : Q.Piece i i') (g : Q.mapClass.Rep) : ColouredCobordism M M' where
  toColouredXGraph := Q.toColouredXGraph.comap g A.isInclusion
  source := .comap g A.isInclusion i Q.source A.source A.map_source
  target := .comap g A.isInclusion i' Q.target A.target A.map_target

end FurtherTheory.GraphHQFT.ColouredCobordism

end
