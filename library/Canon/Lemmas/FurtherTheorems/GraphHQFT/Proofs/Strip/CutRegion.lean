/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Collar.Push
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Union
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CutChoice
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.FrontStar
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.RegularRegion
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.SheetShift
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ShiftGluing

/-!
# The region of a composite

If the strips of a composite are those of both parts, then the exterior of its graph is glued from
the exteriors of the graphs of both parts along the triangles of the frame between them.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.Choice.region`: the exterior of the graph of
  a composite with the paths of both parts.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.Choice.gluing`: it is glued from two regions.
-/

open Set Function Topology CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum
  RibbonGraphB AlgebraicTopology
open FurtherTheorems.GraphHQFT (Region Shift)
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open RibbonGraph (sheet)

/-- The corners of the triangles are on the strips. -/
theorem RibbonGraph.StripMap.face_vertex_mem_core {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}
    (A : Γ.StripMap) (ρ : Γ.Flank → Bool) (a : Γ.Flank × Bool) (l : Fin 3) :
    A.face ρ a (stdSimplex.vertex l) ∈ Γ.core := by
  have hm := RibbonGraph.corner_mem (ρ a.1) a.2 l
  exact mem_iUnion.2 ⟨a.1, (_, 0, _), ⟨hm.1, rfl, hm.2⟩,
    ((A.face_vertex ρ a l).trans (RibbonGraph.sheet_outward _ _ _)).symm⟩

/-- The corners of the triangles of two graphs with the same strips. -/
theorem RibbonGraph.StripMap.face_vertex_eq {V W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V}
    {Γ' : RibbonGraph W} {A : Γ.StripMap} {A' : Γ'.StripMap} {j : V.W → W.W}
    {h : Fin Γ.arcs × Bool} {h' : Fin Γ'.arcs × Bool} (H : ∀ p ∈ RibbonGraph.stripBox,
      RibbonGraph.block (h', false) ((A'.map h' p).1, 0, (A'.map h' p).2) =
        j (RibbonGraph.block (h, false) ((A.map h p).1, 0, (A.map h p).2))) (o near : Bool)
    {ρ : Γ.Flank → Bool} {ρ' : Γ'.Flank → Bool} (hρ : ρ' (h', o) = ρ (h, o)) (l : Fin 3) :
    A'.face ρ' ((h', o), near) (stdSimplex.vertex l) =
      j (A.face ρ ((h, o), near) (stdSimplex.vertex l)) := by
  have hm := RibbonGraph.corner_mem (ρ (h, o)) near l
  have key := H _ hm
  simp only [RibbonGraph.corner, A.map_corner, A'.map_corner] at key
  refine (A'.face_vertex ρ' _ l).trans (Eq.trans ?_ (congrArg j (A.face_vertex ρ _ l)).symm)
  rw [hρ]
  refine (RibbonGraph.sheet_outward _ _ _).trans
    ((RibbonGraph.block_zero_eq _ o false hm).trans (key.trans ?_))
  exact congrArg j ((RibbonGraph.block_zero_eq h false o hm).trans
    (RibbonGraph.sheet_outward (h, o) _ _).symm)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}

section Part

omit [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [PivotalCategoryB γ.GCentre]

variable {φ : FundamentalGroup.Concat X x ≃* G} {P Q : ColouredXGraph S φ} {h : Q.mapClass.Rep}
  {j : P.space.W → Q.space.W} (F : P.Part Q h j)

include F

theorem ColouredXGraph.Part.isInteriorPoint {w : P.space.W} (hw : (𝓡∂ (2 + 1)).IsInteriorPoint w) :
    (𝓡∂ (2 + 1)).IsInteriorPoint (j w) :=
  ((F.contMDiff w).mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    (F.isPreserving.bijective_mfderiv w).2 hw

/-- Parts of coloured graphs carry local classes along. -/
theorem ColouredXGraph.Part.isLocalCycleAt {w : P.space.W} (hw : (𝓡∂ (2 + 1)).IsInteriorPoint w)
    {c : singularChain P.space.W 3}
    (hc : Manifold.IsLocalCycleAt P.space.orientation.toOrientation c w) :
    Manifold.IsLocalCycleAt Q.space.orientation.toOrientation
      (singularChainPush 3 ⟨j, F.isClosedEmbedding.continuous⟩ c) (j w) :=
  FurtherTheorems.GraphHQFT.isLocalCycleAt_of_preservesAt
    (f := ⟨j, F.isClosedEmbedding.continuous⟩) F.isClosedEmbedding.injective hw
      ((F.contMDiff w).mdifferentiableAt (by simp))
        ((ManifoldOrientation.preservesAt_toOrientation_iff _ _ _).2 (F.isPreserving w)) hc

end Part

variable {T : PointedEilenbergMacLaneOne G X x}

section Frame

variable {M N : ColouredSurface S T.fundamentalGroupEquiv} {P : ColouredCobordism M N}
  {a : Frame M} {b : Frame N} (ha : P.source.Fits a) (hb : P.target.Fits b)

include ha hb

/-- The triangles of the frame of the incoming end cover its points off the blocks. -/
theorem ColouredCobordism.exists_tri_source {m : M.M} (h : P.source.toFun m ∈ P.graph.exterior) :
    ∃ t q, a.tri t q = m := by
  obtain ⟨t, q, h⟩ := mem_iUnion.1
    ((iUnion_range_frameTri ha hb).superset ⟨h, P.source.mem_boundary m⟩)
  rcases t with t | t
  · exact ⟨t, q, P.source.injective h⟩
  · exact (P.disjoint_range.ne_of_mem (mem_range_self _) (mem_range_self _) h.symm).elim

/-- The triangles of the frame of the outgoing end cover its points off the blocks. -/
theorem ColouredCobordism.exists_tri_target {n : N.M} (h : P.target.toFun n ∈ P.graph.exterior) :
    ∃ t q, b.tri t q = n := by
  obtain ⟨t, q, h⟩ := mem_iUnion.1
    ((iUnion_range_frameTri ha hb).superset ⟨h, P.target.mem_boundary n⟩)
  rcases t with t | t
  · exact (P.disjoint_range.ne_of_mem (mem_range_self _) (mem_range_self _) h).elim
  · exact ⟨t, q, P.target.injective h⟩

end Frame

namespace ColouredCobordism.Composite.Choice

variable {L M N : ColouredSurface S T.fundamentalGroupEquiv} {P : ColouredCobordism L M}
  {P' : ColouredCobordism M N} {Q : ColouredCobordism L N} {D : P.Composite P' Q}
  {a : Frame L} {b : Frame M} {c : Frame N} (d : D.Choice a b c)

/-- The path of both parts at a point off the graph of the composite. -/
def pathOff (w : ↥Q.graph.supportᶜ) : Path (d.whole.map.1.1 w) x :=
  (d.path ⟨w, fun h => w.2 (D.thin_subset h)⟩).cast (d.map_whole _ _ rfl) rfl

/-- **The exterior of the graph of a composite** with the paths of both parts. -/
def region : Region X x :=
  d.whole.region.withMap Q.graph.support d.whole.map.1.1 d.pathOff

/-- The exterior of the first graph in the composite. -/
def embedding₀ (h : d.left.region.IsRegular) : d.left.region.Embedding D.outside d.path where
  map := ⟨D.j₀, D.isClosedEmbedding₀.continuous⟩
  injOn := D.isClosedEmbedding₀.injective.injOn
  mapsTo _ hq := .inl (mem_image_of_mem _ hq)
  isInteriorPoint _ hq := D.part₀.isInteriorPoint (h.inner_subset hq)
  isLocalCycleAt _ hq _ := D.part₀.isLocalCycleAt (h.inner_subset hq)
  notMem q _ hq := by
    rintro (⟨w, hw, e⟩ | ⟨w, hw, e⟩)
    · exact hq (D.isClosedEmbedding₀.injective e ▸ hw)
    · obtain ⟨m, rfl, rfl⟩ := D.isSplit.exists_eq _ _ e.symm
      exact hq ((P.target.mem_marks m).2 ((P'.source.mem_marks m).1 hw))
  path_eq q w _ := d.path_left q w

/-- The exterior of the second graph in the composite. -/
def embedding₁ (h : d.right.region.IsRegular) : d.right.region.Embedding D.outside d.path where
  map := ⟨D.j₁, D.isClosedEmbedding₁.continuous⟩
  injOn := D.isClosedEmbedding₁.injective.injOn
  mapsTo _ hq := .inr (mem_image_of_mem _ hq)
  isInteriorPoint _ hq := D.part₁.isInteriorPoint (h.inner_subset hq)
  isLocalCycleAt _ hq _ := D.part₁.isLocalCycleAt (h.inner_subset hq)
  notMem q _ hq := by
    rintro (⟨w, hw, e⟩ | ⟨w, hw, e⟩)
    · obtain ⟨m, rfl, rfl⟩ := D.isSplit.exists_eq _ _ e
      exact hq ((P'.source.mem_marks m).2 ((P.target.mem_marks m).1 hw))
    · exact hq (D.isClosedEmbedding₁.injective e ▸ hw)
  path_eq q w _ := d.path_right q w

section Gluing

variable (s : D.SheetShift d.left.strips d.right.strips d.whole.strips)

variable (D a c) in
/-- The triangles of the composite in the first part. -/
def index₀ : (P.graph.Flank × Bool) ⊕ a.Tri → (Q.graph.Flank × Bool) ⊕ (a.Tri ⊕ c.Tri) :=
  Sum.map (fun e => (((D.part₀.arc e.1.1.1, e.1.1.2), e.1.2), e.2)) .inl

variable (D a c) in
/-- The triangles of the composite in the second part. -/
def index₁ : (P'.graph.Flank × Bool) ⊕ c.Tri → (Q.graph.Flank × Bool) ⊕ (a.Tri ⊕ c.Tri) :=
  Sum.map (fun e => (((D.part₁.arc e.1.1.1, e.1.1.2), e.1.2), e.2)) .inr

omit [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [PivotalCategoryB γ.GCentre] in
variable (D a c) in
/-- Every triangle of the composite is in one of both parts. -/
theorem exists_index_eq (i : (Q.graph.Flank × Bool) ⊕ (a.Tri ⊕ c.Tri)) :
    (∃ e, index₀ D a c e = i) ∨ ∃ e, index₁ D a c e = i := by
  rcases i with ⟨⟨⟨r, e⟩, o⟩, near⟩ | t | t
  · obtain ⟨r | r, rfl⟩ := D.bijective_arc.2 r
    exacts [.inl ⟨.inl (((r, e), o), near), rfl⟩, .inr ⟨.inl (((r, e), o), near), rfl⟩]
  · exact .inl ⟨.inr t, rfl⟩
  · exact .inr ⟨.inr t, rfl⟩

variable {d} (h₀ : d.left.rises = fun _ => true) (h₁ : d.right.rises = fun _ => true)
  (h : d.whole.rises = fun _ => true)

include h₀ h in
/-- The triangles of the first part are carried to triangles of the composite. -/
theorem face_index₀ (i : (P.graph.Flank × Bool) ⊕ a.Tri) (q : stdSimplex ℝ (Fin 3)) :
    d.region.face (index₀ D a c i) q = s.follow D.j₀ (d.left.region.face (i.map id .inl) q) := by
  rcases i with e | t
  · change sheet _ (d.whole.strips.map _ (∑ i, q i • RibbonGraph.corner (d.whole.rises _) e.2 i)) =
      s.follow D.j₀ (sheet e.1 (d.left.strips.map e.1.1
        (∑ i, q i • RibbonGraph.corner (d.left.rises e.1) e.2 i)))
    rw [h₀, h]
    exact (s.sheet₀ e.1 _ (((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).sum_mem
      (fun i _ => q.2.1 i) q.2.2 fun i _ => RibbonGraph.corner_mem _ _ i)).symm
  · have h := D.source_eq.1 (a.tri t q)
    exact h.trans (s.follow_eq_self (.inr (h ▸ Q.source.mem_boundary _))).symm

include h₁ h in
/-- The triangles of the second part are carried to triangles of the composite. -/
theorem face_index₁ (i : (P'.graph.Flank × Bool) ⊕ c.Tri) (q : stdSimplex ℝ (Fin 3)) :
    d.region.face (index₁ D a c i) q = s.follow D.j₁ (d.right.region.face (i.map id .inr) q) := by
  rcases i with e | t
  · change sheet _ (d.whole.strips.map _ (∑ i, q i • RibbonGraph.corner (d.whole.rises _) e.2 i)) =
      s.follow D.j₁ (sheet e.1 (d.right.strips.map e.1.1
        (∑ i, q i • RibbonGraph.corner (d.right.rises e.1) e.2 i)))
    rw [h₁, h]
    exact (s.sheet₁ e.1 _ (((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).sum_mem
      (fun i _ => q.2.1 i) q.2.2 fun i _ => RibbonGraph.corner_mem _ _ i)).symm
  · have h := D.target_eq.1 (c.tri t q)
    exact h.trans (s.follow_eq_self (.inr (h ▸ Q.target.mem_boundary _))).symm

variable (ha : P.source.Fits a) (hb : P.target.Fits b) (hb' : P'.source.Fits b)
  (hc : P'.target.Fits c) (hP : d.left.region.IsRegular) (hP' : d.right.region.IsRegular)
  (hQ : d.whole.region.IsRegular)

theorem seam_eq (t : b.Tri) (q : stdSimplex ℝ (Fin 3)) :
    (d.embedding₀ hP).map (d.left.region.face (.inr (.inr t)) q) =
      (d.embedding₁ hP').map (d.right.region.face (.inr (.inl t)) q) :=
  D.isSplit.apply_eq _

include ha hb in
/-- The exteriors meet in the triangles of the frame between them. -/
theorem exists_seam_eq₀ : ∀ q ∈ d.left.region.carrier, ∀ q' ∈ d.right.region.carrier,
    (d.embedding₀ hP).map q = (d.embedding₁ hP').map q' →
      ∃ t p, d.left.region.face (.inr (.inr t)) p = q := fun q hq q' _ e => by
  obtain ⟨m, rfl, -⟩ := D.isSplit.exists_eq _ _ e
  obtain ⟨t, p, rfl⟩ := exists_tri_target ha hb hq
  exact ⟨t, p, rfl⟩

include hb' hc in
theorem exists_seam_eq₁ : ∀ q' ∈ d.right.region.carrier, ∀ q ∈ d.left.region.carrier,
    (d.embedding₁ hP').map q' = (d.embedding₀ hP).map q →
      ∃ t p, d.right.region.face (.inr (.inl t)) p = q' := fun q' hq' q _ e => by
  obtain ⟨m, -, rfl⟩ := D.isSplit.exists_eq _ _ e.symm
  obtain ⟨t, p, rfl⟩ := exists_tri_source hb' hc hq'
  exact ⟨t, p, rfl⟩

include h₀ h₁ h in
theorem face_cases (i : d.region.Index) :
    (∃ m, ∀ q, d.region.face i q = s.follow (d.embedding₀ hP).map (d.left.region.face m q)) ∨
      ∃ m, ∀ q, d.region.face i q = s.follow (d.embedding₁ hP').map (d.right.region.face m q) := by
  obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := exists_index_eq D a c i
  exacts [.inl ⟨_, face_index₀ s h₀ h m⟩, .inr ⟨_, face_index₁ s h₁ h m⟩]

include hQ in
theorem isRegular_region : d.region.IsRegular :=
  hQ.withMap hQ.graph_inter_subset hQ.vertex_notMem

variable (d) in
/-- The exterior of the graph of a composite, with the paths of both parts that are carried along a
shift. -/
def carried : Region X x :=
  d.region.carry s.toShift d.map_whole d.path

/-- **The exterior of the graph of a composite is glued from the exteriors of the graphs of both
parts** along the triangles of the frame between them. -/
def gluing : ((d.embedding₀ hP).wide (E := d.region) s.toShift).Gluing
    ((d.embedding₁ hP').wide (E := d.region) s.toShift) (d.carried s) T.fundamentalGroupEquiv where
  left := (d.embedding₀ hP).part (E := d.region) s.toShift D.thin_subset d.map_whole
  right := (d.embedding₁ hP').part (E := d.region) s.toShift D.thin_subset d.map_whole
  carrier_subset w hw := by
    obtain ⟨⟨_, ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩⟩, e⟩ := s.map.surjective ⟨w, hw⟩
    · exact .inl ⟨q, hq, ((d.embedding₀ hP).follow_eq (E := d.region) s.toShift hq).trans
        (congrArg Subtype.val e)⟩
    · exact .inr ⟨q, hq, ((d.embedding₁ hP').follow_eq (E := d.region) s.toShift hq).trans
        (congrArg Subtype.val e)⟩
  Common := b.Tri
  first t := .inr (.inr t)
  second t := .inr (.inl t)
  injective_first := Sum.inr_injective.comp Sum.inr_injective
  injective_second := Sum.inr_injective.comp Sum.inl_injective
  face_eq t q := s.follow_congr (seam_eq hP hP' t q)
  exists_of_eq q hq q' hq' e := exists_seam_eq₀ ha hb hP hP' q hq q' hq'
    ((d.embedding₀ hP).eq_of_follow_eq (E := d.region) (s := s.toShift) (d.embedding₁ hP') hq hq' e)
  exists_left
    | .inl e, _ => ⟨index₀ D a c (.inl e), face_index₀ s h₀ h (.inl e)⟩
    | .inr (.inl t), _ => ⟨index₀ D a c (.inr t), face_index₀ s h₀ h (.inr t)⟩
    | .inr (.inr t), ht => (ht (mem_range_self t)).elim
  exists_right
    | .inl e, _ => ⟨index₁ D a c (.inl e), face_index₁ s h₁ h (.inl e)⟩
    | .inr (.inl t), ht => (ht (mem_range_self t)).elim
    | .inr (.inr t), _ => ⟨index₁ D a c (.inr t), face_index₁ s h₁ h (.inr t)⟩
  face_cases i := by
    obtain ⟨e | t, rfl⟩ | ⟨e | t, rfl⟩ := exists_index_eq D a c i
    exacts [.inl ⟨.inl e, fun ⟨_, h⟩ => Sum.inr_ne_inl h, face_index₀ s h₀ h (.inl e)⟩,
      .inl ⟨.inr (.inl t), fun ⟨_, h⟩ => Sum.inr_ne_inl (Sum.inr_injective h),
        face_index₀ s h₀ h (.inr t)⟩,
      .inr ⟨.inl e, fun ⟨_, h⟩ => Sum.inr_ne_inl h, face_index₁ s h₁ h (.inl e)⟩,
      .inr ⟨.inr (.inr t), fun ⟨_, h⟩ => Sum.inl_ne_inr (Sum.inr_injective h),
        face_index₁ s h₁ h (.inr t)⟩]

section Vertices

variable (hA : ∀ h, ∀ p ∈ RibbonGraph.stripBox, RibbonGraph.block ((D.part₀.arc h.1, h.2), false)
      ((d.whole.strips.map (D.part₀.arc h.1, h.2) p).1, 0,
        (d.whole.strips.map (D.part₀.arc h.1, h.2) p).2) =
    D.j₀ (RibbonGraph.block (h, false)
      ((d.left.strips.map h p).1, 0, (d.left.strips.map h p).2)))
  (hA' : ∀ h, ∀ p ∈ RibbonGraph.stripBox, RibbonGraph.block ((D.part₁.arc h.1, h.2), false)
      ((d.whole.strips.map (D.part₁.arc h.1, h.2) p).1, 0,
        (d.whole.strips.map (D.part₁.arc h.1, h.2) p).2) =
    D.j₁ (RibbonGraph.block (h, false)
      ((d.right.strips.map h p).1, 0, (d.right.strips.map h p).2)))

include h₀ h hA in
/-- The corners of the triangles of the first part do not move. -/
theorem vertex_eq₀ (i : (P.graph.Flank × Bool) ⊕ a.Tri) (l : Fin 3) :
    d.region.face (index₀ D a c i) (stdSimplex.vertex l) =
      D.j₀ (d.left.region.face (i.map id .inl) (stdSimplex.vertex l)) := by
  rcases i with e | t
  · exact RibbonGraph.StripMap.face_vertex_eq (hA e.1.1) e.1.2 e.2 (by rw [h₀, h]) l
  · exact D.source_eq.1 _

include h₁ h hA' in
/-- The corners of the triangles of the second part do not move. -/
theorem vertex_eq₁ (i : (P'.graph.Flank × Bool) ⊕ c.Tri) (l : Fin 3) :
    d.region.face (index₁ D a c i) (stdSimplex.vertex l) =
      D.j₁ (d.right.region.face (i.map id .inr) (stdSimplex.vertex l)) := by
  rcases i with e | t
  · exact RibbonGraph.StripMap.face_vertex_eq (hA' e.1.1) e.1.2 e.2 (by rw [h₁, h]) l
  · exact D.target_eq.1 _

include h₀ h₁ h hA hA' hP hP' hQ in
theorem vertex_mem (i : d.region.Index) (l : Fin 3) : d.region.face i (stdSimplex.vertex l) ∈
    D.outside ∩ (Q.graph.core ∩ Q.graph.exterior ∪ (𝓡∂ (2 + 1)).boundary Q.space.W) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := exists_index_eq D a c i
    · exact .inl (vertex_eq₀ h₀ h hA m l ▸ mem_image_of_mem _ (hP.isProper.face_mem _ _))
    · exact .inr (vertex_eq₁ h₁ h hA' m l ▸ mem_image_of_mem _ (hP'.isProper.face_mem _ _))
  · rcases i with e | t | t
    · exact .inl ⟨RibbonGraph.StripMap.face_vertex_mem_core _ _ e l,
        hQ.isProper.face_mem (.inl e) _⟩
    · exact .inr (Q.source.mem_boundary _)
    · exact .inr (Q.target.mem_boundary _)

end Vertices

end Gluing

end ColouredCobordism.Composite.Choice

end FurtherTheory.GraphHQFT

end
