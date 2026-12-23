/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Components.Graph
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Components.Pullback

/-!
# Coloured graphs on components

A coloured `G`-graph in a manifold gives one on some components of the manifold.  The colours of its
tracks are those of their images.

## Main definitions

* `FurtherTheory.GraphHQFT.GGraph.comap`: the `G`-graph on some components.
* `FurtherTheory.GraphHQFT.ColouredXGraph.comap`: the coloured `G`-graph on some components.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {V W : HQFT.Cobordism.{0} 2} {u : V.W → W.W}

/-- The components over a component are carried onto it. -/
theorem IsInclusion.preimage_connectedComponent (hu : IsInclusion u) (w : V.W) :
    u ⁻¹' connectedComponent (u w) = connectedComponent w := by
  have hr := hu.isClopen_range.connectedComponent_subset (mem_range_self w)
  refine Subset.antisymm ?_ (hu.isOpenEmbedding.continuous.mapsTo_connectedComponent w)
  exact (isPreconnected_connectedComponent.preimage_of_isOpenMap hu.injective
    hu.isOpenEmbedding.isOpenMap hr).subset_connectedComponent mem_connectedComponent

/-- A component is carried onto a component. -/
theorem IsInclusion.image_connectedComponent (hu : IsInclusion u) (w : V.W) :
    u '' connectedComponent w = connectedComponent (u w) := by
  rw [← hu.preimage_connectedComponent, image_preimage_eq_of_subset
    (hu.isClopen_range.connectedComponent_subset (mem_range_self w))]

/-- A component meets the boundary if its image does. -/
theorem IsInclusion.disjoint_boundary_iff (hu : IsInclusion u) (w : V.W) :
    Disjoint (connectedComponent (u w)) ((𝓡∂ (2 + 1)).boundary W.W) ↔
      Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary V.W) := by
  rw [← hu.image_connectedComponent, disjoint_left, disjoint_left, forall_mem_image]
  simp only [hu.mem_boundary_iff]

namespace RibbonGraph

variable (Γ : RibbonGraph W) (hu : IsInclusion u)

/-- The image of a stratum. -/
def stratum : (Γ.comap hu).Stratum → Γ.Stratum :=
  Sum.map (fun a => (Γ.partArc (range u) a).1) fun c => (Γ.partCoupon (range u) c).1

theorem apply_thick (e : (Γ.comap hu).Stratum) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    u ((Γ.comap hu).thick e p) = Γ.thick (Γ.stratum hu e) p := by
  cases e with
  | inl a =>
    exact Γ.apply_back (e' := .inl _) (Γ.partArc _ a).2 hu.isClopen_range (Γ.partArc _ a).2 hp
  | inr c =>
    exact Γ.apply_back (e' := .inr _) (Γ.partCoupon _ c).2 hu.isClopen_range (Γ.partCoupon _ c).2 hp

/-- A thickened stratum that meets the components is one of them. -/
theorem exists_thick_eq {w : V.W} {e : Γ.Stratum} {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (h : Γ.thick e p = u w) : ∃ e', Γ.stratum hu e' = e ∧ (Γ.comap hu).thick e' p = w := by
  have he : Γ.InPart (range u) e := (Γ.thick_mem_iff hu.isClopen_range hp).1 ⟨w, h.symm⟩
  obtain ⟨e', rfl⟩ : ∃ e', Γ.stratum hu e' = e := by
    cases e with
    | inl a => exact ⟨.inl ((Γ.partArc _).symm ⟨a, he⟩),
        congrArg (Sum.inl ∘ Subtype.val) ((Γ.partArc _).apply_symm_apply _)⟩
    | inr c => exact ⟨.inr ((Γ.partCoupon _).symm ⟨c, he⟩),
        congrArg (Sum.inr ∘ Subtype.val) ((Γ.partCoupon _).apply_symm_apply _)⟩
  exact ⟨e', rfl, hu.injective ((Γ.apply_thick hu e' hp).trans h)⟩

/-- The points of the graph on some components. -/
theorem mem_support_comap_iff (w : V.W) : w ∈ (Γ.comap hu).support ↔ u w ∈ Γ.support := by
  constructor
  · rintro (hw | hw) <;> obtain ⟨e, p, hp, rfl⟩ := mem_iUnion.1 hw
    · exact .inl (mem_iUnion.2 ⟨_, p, hp, (Γ.apply_thick hu (.inr e) (square_subset hp)).symm⟩)
    · exact .inr (mem_iUnion.2 ⟨_, p, hp, (Γ.apply_thick hu (.inl e) (line_subset hp)).symm⟩)
  · rintro (hw | hw) <;> obtain ⟨e, p, hp, h⟩ := mem_iUnion.1 hw
    · obtain ⟨e' | e', he, rfl⟩ := Γ.exists_thick_eq hu (e := .inr e) (square_subset hp) h
      · cases he
      · exact .inl (mem_iUnion.2 ⟨e', p, hp, rfl⟩)
    · obtain ⟨e' | e', he, rfl⟩ := Γ.exists_thick_eq hu (e := .inl e) (line_subset hp) h
      · exact .inr (mem_iUnion.2 ⟨e', p, hp, rfl⟩)
      · cases he

/-- The inclusion off the graphs. -/
def offGraph : C(↥(Γ.comap hu).supportᶜ, ↥Γ.supportᶜ) :=
  ⟨fun w => ⟨u w, fun h => w.2 ((Γ.mem_support_comap_iff hu w).2 h)⟩,
    (hu.isOpenEmbedding.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem offGraph_copy (e : (Γ.comap hu).Stratum) :
    Γ.offGraph hu ((Γ.comap hu).copy e) = Γ.copy (Γ.stratum hu e) :=
  Subtype.ext (Γ.apply_thick hu e ⟨by norm_num [centre], by norm_num [centre], by norm_num⟩)

end RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace MappedGraph

variable (P : MappedGraph X x) {u : V.W → P.space.W} (hu : IsInclusion u)

/-- **The `G`-graph on some components.** -/
def comap : MappedGraph X x where
  space := V
  graph := P.graph.comap hu
  points := u ⁻¹' P.points
  point_mem p hp := by
    obtain ⟨h₁, h₂, y, hy, hy'⟩ := P.point_mem _ hp
    rw [← hu.image_connectedComponent] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨fun h => h₁ ((P.graph.mem_support_comap_iff hu p).1 h),
      (hu.disjoint_boundary_iff p).1 h₂, w, hw, (P.graph.mem_support_comap_iff hu w).2 hy'⟩
  existsUnique_point w hw hd := by
    obtain ⟨p, ⟨hp, hpw⟩, H⟩ := P.existsUnique_point _ ((P.graph.mem_support_comap_iff hu w).1 hw)
      ((hu.disjoint_boundary_iff w).2 hd)
    rw [← hu.image_connectedComponent] at hpw
    obtain ⟨q, hq, rfl⟩ := hpw
    refine ⟨q, ⟨hp, hq⟩, fun q' hq' => hu.injective (H _ ⟨hq'.1, ?_⟩)⟩
    rw [← hu.image_connectedComponent]
    exact mem_image_of_mem u hq'.2
  map := P.map.comp (P.graph.offGraph hu)
  map_basepoint p hp := P.map_basepoint _ (hp.imp (hu.mem_boundaryPoints _).2 id)
  mapClass := _
  mk_map := rfl

/-- It is carried into the whole graph. -/
def comapEmbedding : (P.comap hu).Embedding P u where
  isClosedEmbedding := ⟨hu.isOpenEmbedding.isEmbedding, hu.isClopen_range.1⟩
  contMDiff := hu.isLocalDiffeomorph.contMDiff
  isPreserving := hu.isPreserving
  arc a := P.graph.partArc (range u) a
  coupon c := P.graph.partCoupon (range u) c
  legs_eq _ top := (P.graph.map_partLegs hu.isClopen_range _ top).symm
  arc_eq r _ hp := (P.graph.apply_thick hu (.inl r) hp).symm
  coupon_eq c _ hp := (P.graph.apply_thick hu (.inr c) hp).symm
  map_eq _ _ h := congrArg P.map (Subtype.ext h)

theorem mem_support_comap (w : V.W) (h : u w ∈ P.graph.support) :
    w ∈ (P.comap hu).graph.support :=
  (P.graph.mem_support_comap_iff hu w).2 h

theorem mem_points_comap (p : V.W) (h : p ∈ boundaryPoints V ∪ (P.comap hu).points) :
    u p ∈ boundaryPoints P.space ∪ P.points :=
  h.imp (hu.mem_boundaryPoints _).2 id

end MappedGraph

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredXGraph

variable (P : ColouredXGraph S φ) (g : P.mapClass.Rep) {u : V.W → P.space.W} (hu : IsInclusion u)

/-- The `G`-graph on some components is carried into the whole one. -/
abbrev inclusion : ((P.withMap g).toMappedGraph.comap hu).Embedding (P.withMap g).toMappedGraph u :=
  (P.withMap g).comapEmbedding hu

/-- **The coloured `G`-graph on some components.** -/
def comap : ColouredXGraph S φ where
  toXGraph := ((P.withMap g).toMappedGraph.comap hu).toGGraph
  colouring := (P.inclusion g hu).colouring ((P.withMap g).mem_support_comap hu)
    ((P.withMap g).mem_points_comap hu) P.colouring

variable {P g hu}

/-- The image of a base point. -/
abbrev point (p : (P.comap g hu).Point) : P.Point :=
  (P.inclusion g hu).point ((P.withMap g).mem_support_comap hu)
    ((P.withMap g).mem_points_comap hu) p

/-- The image of a track of an arc. -/
abbrev track {p : (P.comap g hu).Point} {r : Fin (P.comap g hu).graph.arcs}
    (τ : (P.comap g hu).Track p (.inl r)) {r' : Fin P.graph.arcs}
    (hr : r' = P.graph.partArc (range u) r) : P.Track (point p) (.inl r') :=
  (P.inclusion g hu).track ((P.withMap g).mem_support_comap hu) ((P.withMap g).mem_points_comap hu)
    τ hr

end ColouredXGraph

end FurtherTheory.GraphHQFT

end
