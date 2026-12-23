/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Cobordism.Ends
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Marks

/-!
# Tracks of marked points in coloured cobordisms

The chosen tracks of the marked points of both surfaces lead to the free ends of the arcs.

## Main definitions

* `FurtherTheorems.GraphHQFT.LabelledSurface.EndIso.tipTrack`: a track of a marked point of a surface
  as a track off a graph.
* `FurtherTheorems.GraphHQFT.GraphCobordism.tipTrack`, `markIso`: the track of a marked point in a
  coloured cobordism, and the isomorphism of the colours there.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat HQFT
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace LabelledSurface.EndIso

variable {M : LabelledSurface S φ} {P : GGraph X x} {u : Colouring S φ P}
  {B : XManifold.{0} PUnit.{1} PUnit.unit 2} {i : B.M → P.space.W}
  {f : {m // i m ∉ P.graph.support} → X} {o : Bool}

/-- The map `i` embeds the pointed surface `B` into the boundary. -/
structure IsEnd (P : GGraph X x) (B : XManifold.{0} PUnit.{1} PUnit.unit 2)
    (i : B.M → P.space.W) : Prop where
  continuous : Continuous i
  injective : Injective i
  range_subset : range i ⊆ (𝓡∂ (2 + 1)).boundary P.space.W
  image_basepoints : i '' B.basepoints ⊆ boundaryPoints P.space

variable (E : M.EndIso u B i f o) (hi : IsEnd P B i)

/-- The surface off the marked points, in the manifold off the graph. -/
def offGraph : C(M.Off, ↥P.graph.supportᶜ) :=
  E.off hi.continuous hi.injective hi.range_subset

/-- A base point of the surface as one of the graph. -/
def point (p : M.Point) : P.Point :=
  ⟨E.offGraph hi p.1, .inl (hi.image_basepoints ⟨_, E.image_basepoints ▸ ⟨_, p.2, rfl⟩, rfl⟩)⟩

/-- A track of a marked point as a track off the graph. -/
def tipTrack {p : M.Point} {a : Fin M.marks} (γ : M.Track p a) :
    P.TipTrack (E.point hi p) (E.tip a).1 :=
  (γ.map (E.offGraph hi)).cast rfl (Subtype.ext (E.copyPoint_eq a))

theorem carries_tipTrack {p : M.Point} {a : Fin M.marks} (γ : M.Track p a) :
    Carries (i ∘ E.toDiffeomorph) γ (E.tipTrack hi γ) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  exact ⟨γ, _, rfl, rfl, fun _ => rfl⟩

/-- Both tracks have the same image in the target. -/
theorem image_tipTrack (g : P.mapClass.Rep)
    (hg : ∀ m : M.Off, g.1.1 (E.offGraph hi m) = M.charMap.1 m) {p : M.Point} {a : Fin M.marks}
    (γ : M.Track p a) : GGraph.image g (E.tipTrack hi γ) = (TiledSurface.image γ).cast rfl
      ((congrArg g.1.1 (Subtype.ext (E.copyPoint_eq a))).trans (hg (M.pushed a))) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => hg (γ s)))

end LabelledSurface.EndIso

namespace GraphCobordism

open LabelledSurface.EndIso (IsEnd)

variable {M N : LabelledSurface S φ} (W : GraphCobordism M N)

theorem isEnd₀ : IsEnd W.toXGraph W.bare.xBase₀ W.space.incl₀ where
  continuous := W.space.isClosedEmbedding₀.continuous
  injective := W.space.isClosedEmbedding₀.injective
  range_subset := subset_union_left.trans W.space.range_union.subset
  image_basepoints := subset_union_left

theorem isEnd₁ : IsEnd W.toXGraph W.bare.xBase₁ W.space.incl₁ where
  continuous := W.space.isClosedEmbedding₁.continuous
  injective := W.space.isClosedEmbedding₁.injective
  range_subset := subset_union_right.trans W.space.range_union.subset
  image_basepoints := subset_union_right

theorem freeEnds_snd (i : Marks M N) : (W.freeEnds i).2 = markEnd i := by
  rcases i with a | a
  exacts [(W.source.tip_snd a).trans (beq_false _), (W.target.tip_snd a).trans (beq_true _)]

/-- The base point of the chosen track of a marked point. -/
def trackPoint : Marks M N → W.Point :=
  Sum.elim (fun a => W.source.point W.isEnd₀ (M.track a).1) fun a =>
    W.target.point W.isEnd₁ (N.track a).1

/-- The chosen track of a marked point, off the graph. -/
def tipTrack : ∀ i, W.TipTrack (W.trackPoint i) (W.freeEnds i)
  | .inl a => W.source.tipTrack W.isEnd₀ (M.track a).2
  | .inr a => W.target.tipTrack W.isEnd₁ (N.track a).2

/-- The isomorphism of the colours at a marked point. -/
def markIso : ∀ i, W.colouring.colour (W.tipTrack i).track ≅ markColour i
  | .inl a => W.source.colourIso (W.source.tipTrack W.isEnd₀ (M.track a).2)
      (W.source.carries_tipTrack W.isEnd₀ _)
  | .inr a => W.target.colourIso (W.target.tipTrack W.isEnd₁ (N.track a).2)
      (W.target.carries_tipTrack W.isEnd₁ _)

variable {W} (g : W.Rep)

theorem map_source (m : M.Off) : g.1.1.1 (W.source.offGraph W.isEnd₀ m) = M.charMap.1 m :=
  (g.2.1 ⟨_, (W.source.offGraph W.isEnd₀ m).2⟩).trans (W.source.map_eq m _)

theorem map_target (m : N.Off) : g.1.1.1 (W.target.offGraph W.isEnd₁ m) = N.charMap.1 m :=
  (g.2.2 ⟨_, (W.target.offGraph W.isEnd₁ m).2⟩).trans (W.target.map_eq m _)

theorem map_freeEnds (i : Marks M N) : g.1.1.1 (W.graph.copyPoint (.inl (W.freeEnds i).1)
    (RibbonGraph.endPlace (W.freeEnds i).2)) = markPoint i := by
  rcases i with a | a
  · exact (congrArg g.1.1.1 (Subtype.ext (W.source.copyPoint_eq a))).trans (map_source g _)
  · exact (congrArg g.1.1.1 (Subtype.ext (W.target.copyPoint_eq a))).trans (map_target g _)

/-- The image of the chosen track of a marked point. -/
theorem image_tipTrack (i : Marks M N) :
    GGraph.image g.1 (W.tipTrack i) = (markTrack i).cast rfl (map_freeEnds g i) := by
  rcases i with a | a
  · exact W.source.image_tipTrack W.isEnd₀ g.1 (map_source g) _
  · exact W.target.image_tipTrack W.isEnd₁ g.1 (map_target g) _

end GraphCobordism

end FurtherTheorems.GraphHQFT

end
