/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.MarkedPart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.PartEmbedding
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Union

/-!
# Disjoint unions of coloured cobordisms as upright graphs

A coloured cobordism on some components of the manifold of another one is a part of it as an upright
graph.  So the disjoint union of two coloured cobordisms is one of upright graphs.

## Main definitions

* `FurtherTheorems.GraphHQFT.GraphCobordism.partForm`: the upright graph of a coloured cobordism on
  some components of the manifold of another one is a part of the upright graph there.

## Main results

* `FurtherTheorems.GraphHQFT.GraphCobordism.IsUnion.exists_union`: disjoint unions.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB AlgebraicTopology
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.GraphCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

section Part

variable {M M' L L' : LabelledSurface S φ} {W₀ : GraphCobordism M M'} {W : GraphCobordism L L'}
  {i : M.M → L.M} {i' : M'.M → L'.M} {g₀ : W₀.Rep} {g : W.Rep} {j : C(W₀.space.W, W.space.W)}
  {arc : Fin W₀.graph.arcs → Fin W.graph.arcs} {coupon : Fin W₀.graph.coupons → Fin W.graph.coupons}
  {F : GGraph.IsPart g₀.1 g.1 j arc coupon} (Φ : F.ColouringIso W₀.colouring W.colouring)
  (hs : W₀.source.Extends W.source i Φ) (ht : W₀.target.Extends W.target i' Φ)
  (hj : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j) (hi : Injective j)
  (ho : W₀.space.orientation.IsPreserving W.space.orientation j)
  (h₀ : ∀ c, IsUprightAt W₀.graph c) (h : ∀ c, IsUprightAt W.graph c)
  (r₀ : (W₀.withMap g₀).Reading) (r : (W.withMap g).Reading)

include hj in
/-- The boundary is kept. -/
theorem mapsTo_boundary : MapsTo j ((𝓡∂ (2 + 1)).boundary W₀.space.W)
    ((𝓡∂ (2 + 1)).boundary W.space.W) := fun w hw =>
  ((hj w).isBoundaryPoint_iff (by simp)).1 hw

include hj hi ho in
/-- Local cycles are kept. -/
theorem isLocalCycleAt_part (v : W₀.space.W) (hv : (𝓡∂ (2 + 1)).IsInteriorPoint v)
    (c : singularChain W₀.space.W 3)
    (hc : Manifold.IsLocalCycleAt W₀.space.orientation.toOrientation c v) :
    Manifold.IsLocalCycleAt W.space.orientation.toOrientation (singularChainPush 3 j c) (j v) :=
  hc.push (by simp) j hv (((hj v).isInteriorPoint_iff (by simp)).1 hv)
    ((hj v).mdifferentiableAt (by simp))
    ((HQFT.ManifoldOrientation.preservesAt_toOrientation_iff _ _ _).2 (ho v)) fun _ h => hi h

/-- The embedding of the upright graph. -/
def partEmbedding : (UprightGraph.ofRibbonGraph h₀).Embedding (UprightGraph.ofRibbonGraph h) :=
  GraphPart.toEmbedding (P := (W₀.withMap g₀).toMappedGraph) (Q := (W.withMap g).toMappedGraph) F
    (mapsTo_boundary hj) hi (isLocalCycleAt_part hj hi ho) h₀ h

include hs ht in
/-- The isomorphisms of the colours of a marked point in both graphs. -/
theorem markIso_part {a : Marks M M'} {b : Marks L L'}
    (hab : markTile b (1 / 2, 0) = (markTile a (1 / 2, 0)).map i i')
    (hr : (W.freeEnds b).1 = arc (W₀.freeEnds a).1) (e : markColour b = markColour a)
    (h₁ : GGraph.DiffersBy φ g.1 g₀.1 (W.tipTrack b).track (W₀.tipTrack a).track 1) :
    W.markIso b = Φ.iso (W.tipTrack b).track (W₀.tipTrack a).track hr 1 h₁ ≪≫
      S.action.unitIso.app _ ≪≫ W₀.markIso a ≪≫ eqToIso e.symm := by
  rcases a with a | a <;> rcases b with b | b
  · exact hs.2 (Sum.inl_injective hab).symm e _ _ _ _ hr h₁
  · cases hab
  · cases hab
  · exact ht.2 (Sum.inr_injective hab).symm e _ _ _ _ hr h₁

/-- **A coloured cobordism on some components** of the manifold of another one is a part of it as an
upright graph. -/
def partForm : (W₀.form h₀ r₀).Part (W.form h r) i i' where
  embedding := partEmbedding (F := F) hj hi ho h₀ h
  isLocalDiffeomorph := hj
  isPreserving := ho
  map_arc r _ hp := (GraphPart.arc_eq (P := (W₀.withMap g₀).toMappedGraph)
    (Q := (W.withMap g).toMappedGraph) F (mapsTo_boundary hj) r hp).symm
  place_eq m := by
    rcases m with m | m
    exacts [hs.1 m, ht.1 m]
  agree := GraphPart.agree (P := (W₀.withMap g₀).toMappedGraph) (Q := (W.withMap g).toMappedGraph) F
    (mapsTo_boundary hj) hi (isLocalCycleAt_part hj hi ho) h₀ h
  colouringIso := GraphPart.colouringIso (P := (W₀.withMap g₀).toMappedGraph)
    (Q := (W.withMap g).toMappedGraph) (mapsTo_boundary hj) hi (isLocalCycleAt_part hj hi ho) h₀ h Φ
    r₀.frame r.frame r₀.colour_mem r.colour_mem
  compIso_colourIso a b hab hr e hh :=
    (congrArg (S.action.compIso hh _) (GraphPart.arcIso_toEmbedding
      (P := (W₀.withMap g₀).toMappedGraph) (Q := (W.withMap g).toMappedGraph) (mapsTo_boundary hj)
        hi (isLocalCycleAt_part hj hi ho) h₀ h Φ r₀.frame r.frame hr)).trans
      (compIso_colourIso_part Φ h₀ h r₀ r hr.symm _ hh e (markIso_part Φ hs ht hab hr.symm e))

end Part

variable {M M' N N' L L' : LabelledSurface S φ} {W₀ : GraphCobordism M M'}
  {W₁ : GraphCobordism N N'} {W : GraphCobordism L L'} {D : M.DisjointUnion N L}
  {D' : M'.DisjointUnion N' L'}

/-- **The disjoint union of coloured cobordisms** is one of upright graphs, for some maps and all
readings. -/
theorem IsUnion.exists_union (H : W₀.IsUnion W₁ W D D') (h₀ : ∀ c, IsUprightAt W₀.graph c)
    (h₁ : ∀ c, IsUprightAt W₁.graph c) (h : ∀ c, IsUprightAt W.graph c) :
    ∃ (g₀ : W₀.Rep) (g₁ : W₁.Rep) (g : W.Rep), ∀ (r₀ : (W₀.withMap g₀).Reading)
      (r₁ : (W₁.withMap g₁).Reading) (r : (W.withMap g).Reading),
        Nonempty ((W₀.form h₀ r₀).Union (W₁.form h₁ r₁) (W.form h r) D D') := by
  obtain ⟨U, hs₀, hs₁, ht₀, ht₁⟩ := H
  refine ⟨U.g₀, U.g₁, U.g, fun r₀ r₁ r => ⟨?_⟩⟩
  exact {
    left := partForm (F := U.isPart₀) (j := ⟨U.i, U.isLocalDiffeomorph_i.contMDiff.continuous⟩)
      U.colouringIso₀ hs₀ ht₀ U.isLocalDiffeomorph_i U.injective_i U.isPreserving_i h₀ h r₀ r
    right := partForm (F := U.isPart₁) (j := ⟨U.j, U.isLocalDiffeomorph_j.contMDiff.continuous⟩)
      U.colouringIso₁ hs₁ ht₁ U.isLocalDiffeomorph_j U.injective_j U.isPreserving_j h₁ h r₁ r
    isCompl_range := U.isCompl_range
    surjective_arc := U.bijective_arc.2
    surjective_coupon := U.bijective_coupon.2 }

end FurtherTheorems.GraphHQFT.GraphCobordism

end
