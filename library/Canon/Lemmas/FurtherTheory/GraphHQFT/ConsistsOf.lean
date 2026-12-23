/-
Graphs that are glued from two others.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.BasePoints
import Canon.Lemmas.FurtherTheory.GraphHQFT.Embedding
import Canon.Lemmas.FurtherTheory.GraphHQFT.Inner
import Canon.Lemmas.HQFT.StateSum.Homeomorphs

/-!
# Graphs that are glued from two others

A coloured graph is glued from two others in the interior, or their disjoint union, if both are
embedded in it and every stratum comes from exactly one of them.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredXGraph.Part.embedding`: parts in the interior are embedded.
* `FurtherTheory.GraphHQFT.ColouredMappedGraph.Embedding.part`: embedded graphs are parts.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace ColouredXGraph

section Cobordism

variable {V V' W : XCobordism.{0} X x 2}

/-- Two glued cobordisms meet only in the glued surface. -/
theorem exists_eq_of_gluing {f : V.xBase₁.XHomeomorph V'.xBase₀} (g : XCobordism.Gluing V V' W f)
    {p : V.W} {q : V'.W} (h : g.j₀ p = g.j₁ q) :
    ∃ m, V.incl₁ m = p ∧ V'.incl₀ (f.toDiffeomorph m) = q := by
  obtain ⟨m, hm⟩ : g.j₀ p ∈ range (g.j₀ ∘ V.incl₁) := g.range_inter ▸ ⟨⟨p, rfl⟩, q, h.symm⟩
  exact ⟨m, g.isClosedEmbedding₀.injective hm,
    g.isClosedEmbedding₁.injective ((g.glue m).symm.trans (hm.trans h))⟩

/-- The interiors of two glued cobordisms do not meet the other one. -/
theorem disjoint_interior_of_gluing {f : V.xBase₁.XHomeomorph V'.xBase₀}
    (g : XCobordism.Gluing V V' W f) :
    Disjoint (g.j₀ '' (𝓡∂ (2 + 1)).interior V.W) (range g.j₁) ∧
      Disjoint (g.j₁ '' (𝓡∂ (2 + 1)).interior V'.W) (range g.j₀) := by
  have hb : ∀ (V : HQFT.Cobordism.{0} 2) {w : V.W}, w ∈ (𝓡∂ (2 + 1)).interior V.W →
      w ∉ range V.incl₀ ∪ range V.incl₁ := fun V w hw hb =>
    disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := V.W)) hw (V.range_union ▸ hb)
  constructor <;> refine disjoint_left.2 ?_
  · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    obtain ⟨m, rfl, -⟩ := exists_eq_of_gluing g hq.symm
    exact hb _ hp (.inr ⟨_, rfl⟩)
  · rintro _ ⟨q, hq, rfl⟩ ⟨p, hp⟩
    obtain ⟨m, -, rfl⟩ := exists_eq_of_gluing g hp
    exact hb _ hq (.inl ⟨_, rfl⟩)

/-- The base points of the boundary of a glued cobordism are among those of the pieces. -/
theorem boundaryPoints_subset_of_gluing {f : V.xBase₁.XHomeomorph V'.xBase₀}
    (g : XCobordism.Gluing V V' W f) : boundaryPoints W.toCobordism ⊆
      g.j₀ '' boundaryPoints V.toCobordism ∪ g.j₁ '' boundaryPoints V'.toCobordism := by
  rintro _ (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
  · obtain ⟨m, hm', rfl⟩ := (g.base₀.image_basepoints ▸ hm : m ∈ _ '' _)
    exact .inl ⟨V.incl₀ m, .inl ⟨m, hm', rfl⟩, g.incl₀_comp m⟩
  · obtain ⟨m, hm', rfl⟩ := (g.base₁.image_basepoints ▸ hm : m ∈ _ '' _)
    exact .inr ⟨V'.incl₁ m, .inr ⟨m, hm', rfl⟩, g.incl₁_comp m⟩

/-- Two glued cobordisms have the same base points in the glued surface. -/
theorem boundaryPoints_inter_subset {f : V.xBase₁.XHomeomorph V'.xBase₀}
    (g : XCobordism.Gluing V V' W f) :
    g.j₀ '' boundaryPoints V.toCobordism ∩ range g.j₁ ⊆ g.j₁ '' boundaryPoints V'.toCobordism ∧
      g.j₁ '' boundaryPoints V'.toCobordism ∩ range g.j₀ ⊆
        g.j₀ '' boundaryPoints V.toCobordism := by
  have hf : ∀ m : V.xBase₁.M, V.incl₁ m ∈ boundaryPoints V.toCobordism ↔
      V'.incl₀ (f.toDiffeomorph m) ∈ boundaryPoints V'.toCobordism := fun m =>
    incl₁_mem_boundaryPoints_iff.trans
      ((apply_mem_basepoints_iff f).symm.trans incl₀_mem_boundaryPoints_iff.symm)
  constructor
  · rintro _ ⟨⟨p, hp, rfl⟩, q, hq⟩
    obtain ⟨m, rfl, rfl⟩ := exists_eq_of_gluing g hq.symm
    exact ⟨_, (hf m).1 hp, hq⟩
  · rintro _ ⟨⟨q, hq, rfl⟩, p, hp⟩
    obtain ⟨m, rfl, rfl⟩ := exists_eq_of_gluing g hp
    exact ⟨_, (hf m).2 hq, hp⟩

/-- The base points of the boundary of a disjoint union are among those of the pieces. -/
theorem boundaryPoints_subset_of_disjointUnion (D : V.DisjointUnion V' W) :
    boundaryPoints W.toCobordism ⊆
      D.i '' boundaryPoints V.toCobordism ∪ D.j '' boundaryPoints V'.toCobordism := by
  rintro _ (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
  · rcases D.base₀.basepoints.subset hm with ⟨m, hm', rfl⟩ | ⟨m, hm', rfl⟩
    exacts [.inl ⟨V.incl₀ m, .inl ⟨m, hm', rfl⟩, D.incl₀_i m⟩,
      .inr ⟨V'.incl₀ m, .inl ⟨m, hm', rfl⟩, D.incl₀_j m⟩]
  · rcases D.base₁.basepoints.subset hm with ⟨m, hm', rfl⟩ | ⟨m, hm', rfl⟩
    exacts [.inl ⟨V.incl₁ m, .inr ⟨m, hm', rfl⟩, D.incl₁_i m⟩,
      .inr ⟨V'.incl₁ m, .inr ⟨m, hm', rfl⟩, D.incl₁_j m⟩]

/-- The base points of the boundary of a disjoint union in its first piece. -/
theorem mem_boundaryPoints_disjointUnion (D : V.DisjointUnion V' W) (w : V.W) :
    D.i w ∈ boundaryPoints W.toCobordism ↔ w ∈ boundaryPoints V.toCobordism := by
  refine ⟨fun h => (boundaryPoints_subset_of_disjointUnion D h).elim D.injective_i.mem_set_image.1
    fun ⟨v, _, h⟩ => (D.isCompl_range.disjoint.ne_of_mem ⟨w, rfl⟩ ⟨v, rfl⟩ h.symm).elim, ?_⟩
  rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
  exacts [.inl ⟨_, D.base₀.basepoints.ge (.inl ⟨m, hm, rfl⟩), (D.incl₀_i m).symm⟩,
    .inr ⟨_, D.base₁.basepoints.ge (.inl ⟨m, hm, rfl⟩), (D.incl₁_i m).symm⟩]

/-- The boundary of the first piece of a disjoint union stays on the boundary. -/
theorem keepsBoundary_disjointUnion (D : V.DisjointUnion V' W) :
    KeepsBoundary (W := V.toCobordism) (V := W.toCobordism) D.i := by
  refine .of_mapsTo (fun v hv => ?_) (mem_boundaryPoints_disjointUnion D)
  obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := V.range_union.ge hv
  exacts [W.range_union.le (.inl ⟨_, (D.incl₀_i m).symm⟩),
    W.range_union.le (.inr ⟨_, (D.incl₁_i m).symm⟩)]

/-- The disjoint union with the two pieces exchanged. -/
def _root_.HQFT.XCobordism.DisjointUnion.symm (D : V.DisjointUnion V' W) :
    V'.DisjointUnion V W where
  i := D.j
  j := D.i
  isLocalDiffeomorph_i := D.isLocalDiffeomorph_j
  isLocalDiffeomorph_j := D.isLocalDiffeomorph_i
  injective_i := D.injective_j
  injective_j := D.injective_i
  isPreserving_i := D.isPreserving_j
  isPreserving_j := D.isPreserving_i
  isCompl_range := D.isCompl_range.symm
  charMap_i := D.charMap_j
  charMap_j := D.charMap_i
  base₀ := D.base₀.symm
  base₁ := D.base₁.symm
  incl₀_i := D.incl₀_j
  incl₀_j := D.incl₀_i
  incl₁_i := D.incl₁_j
  incl₁_j := D.incl₁_i

end Cobordism

end ColouredXGraph

/-- No arc of a graph in the interior ends on the boundary. -/
theorem GGraph.IsInner.notMem_tip {P : GGraph X x} (hP : P.IsInner) (a : Fin P.graph.arcs × Bool) :
    P.graph.tip a ∉ (𝓡∂ (2 + 1)).boundary P.space.W := fun h =>
  disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := P.space.W))
    (hP (.inr (mem_iUnion.2
      ⟨a.1, (1 / 2, RibbonGraphB.level a.2, 0), ⟨rfl, RibbonGraph.level_mem a.2, rfl⟩, rfl⟩))) h

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A part of a coloured graph is embedded if none of its arcs ends on the boundary. -/
def ColouredXGraph.Part.embedding {P Q : ColouredXGraph S φ} {h : Q.mapClass.Rep}
    {j : P.space.W → Q.space.W} (F : P.Part Q h j) (hP : P.toXGraph.IsInner) :
    (P.withMap F.map).Embedding (Q.withMap h) j where
  isClosedEmbedding := F.isClosedEmbedding
  contMDiff := F.contMDiff
  isPreserving := F.isPreserving
  arc := F.arc
  coupon := F.coupon
  legs_eq := F.isPart.legs_eq
  arc_eq r p hp := by
    obtain ⟨t, -, e, rfl | ⟨e', h, -⟩⟩ := F.isPart.2.2.1 r p hp
    exacts [e, (hP.notMem_tip _ h).elim]
  coupon_eq c p hp := F.isPart.2.1 c hp
  map_eq := F.isPart.2.2.2
  iso := F.colourIso
  iso_left := F.colourIso_detour
  iso_right := F.colourIso_detour'
  hom_natural := F.hom_eq

namespace ColouredMappedGraph

variable {P P' Q : ColouredMappedGraph S φ}

/-- An embedded graph is a part if it keeps the boundary. -/
def Embedding.part {j : P.space.W → Q.space.W} (F : P.Embedding Q j)
    (hb : KeepsBoundary j) (hp : MapsTo j P.points Q.points) :
    P.toColouredXGraph.Part Q.toColouredXGraph Q.rep j where
  isClosedEmbedding := F.isClosedEmbedding
  contMDiff := F.contMDiff
  isPreserving := F.isPreserving
  keepsBoundary := hb
  mapsTo_points := hp
  map := P.rep
  arc := F.arc
  coupon := F.coupon
  isPart := ⟨F.legs_eq, fun c p hp => F.coupon_eq c p hp,
    fun r p hp => ⟨p.2.1, hp.2.1, F.arc_eq r p hp, .inl rfl⟩, F.map_eq⟩
  colourIso := F.iso
  colourIso_detour := F.iso_left
  colourIso_detour' := F.iso_right
  hom_eq := F.hom_natural

/-- The points of a graph that two embedded graphs form. -/
theorem support_subset_of_embedding {P P' Q : MappedGraph X x} {i : P.space.W → Q.space.W}
    {j : P'.space.W → Q.space.W} (F : P.Embedding Q i) (F' : P'.Embedding Q j)
    (ha : IsCompl (range F.arc) (range F'.arc)) (hc : IsCompl (range F.coupon) (range F'.coupon)) :
    Q.graph.support ⊆ i '' P.graph.support ∪ j '' P'.graph.support := by
  rintro _ (h | h) <;> simp only [mem_iUnion] at h <;> obtain ⟨b, ⟨s, t, z⟩, ⟨hs, ht, hz⟩, rfl⟩ := h
  · have hb : (s, t, z) ∈ FieldTheoryResults.SurgeryHQFT.box :=
      ⟨hs, ht, by norm_num [show z = 0 from hz]⟩
    rcases hc.codisjoint.eq_top.ge (mem_univ b) with ⟨b, rfl⟩ | ⟨b, rfl⟩
    exacts [.inl ⟨_, .inl (mem_iUnion.2 ⟨b, _, ⟨hs, ht, hz⟩, rfl⟩), (F.coupon_eq b _ hb).symm⟩,
      .inr ⟨_, .inl (mem_iUnion.2 ⟨b, _, ⟨hs, ht, hz⟩, rfl⟩), (F'.coupon_eq b _ hb).symm⟩]
  · have hb : (s, t, z) ∈ FieldTheoryResults.SurgeryHQFT.box :=
      ⟨by norm_num [show s = 1 / 2 from hs], ht, by norm_num [show z = 0 from hz]⟩
    rcases ha.codisjoint.eq_top.ge (mem_univ b) with ⟨b, rfl⟩ | ⟨b, rfl⟩
    exacts [.inl ⟨_, .inr (mem_iUnion.2 ⟨b, _, ⟨hs, ht, hz⟩, rfl⟩), (F.arc_eq b _ hb).symm⟩,
      .inr ⟨_, .inr (mem_iUnion.2 ⟨b, _, ⟨hs, ht, hz⟩, rfl⟩), (F'.arc_eq b _ hb).symm⟩]

end ColouredMappedGraph

end FurtherTheory.GraphHQFT
