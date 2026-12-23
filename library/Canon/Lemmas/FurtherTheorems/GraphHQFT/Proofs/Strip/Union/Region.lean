/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Homotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Union.Restrict

/-!
# The exterior of a graph on complementary components

The exterior of the graph of a coloured cobordism is the disjoint union of the exteriors of the
graphs of two complementary pieces.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Piece.gluing`: the region of a disjoint union.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT HQFT.StateSum
open DefectTQFT AlgebraicTopology
open FurtherTheorems.GraphHQFT (Region)
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

section

variable {V W : HQFT.Cobordism.{0} 2} {u : V.W → W.W} (hu : IsInclusion u)

include hu in
/-- Local fundamental cycles go to such cycles. -/
theorem IsInclusion.isLocalCycleAt {A : Set V.W} {q : A}
    (hq : (q : V.W) ∈ (𝓡∂ (2 + 1)).interior V.W) {c : singularChain A 3}
    (hc : Manifold.IsLocalCycleAt V.orientation.toOrientation
      (singularChainPush 3 ⟨Subtype.val, continuous_subtype_val⟩ c) q) :
    Manifold.IsLocalCycleAt W.orientation.toOrientation (singularChainPush 3
      ⟨A.domRestrict u, hu.isOpenEmbedding.continuous.continuousOn.domRestrict⟩ c) (u q) := by
  have hd := (hu.isLocalDiffeomorph.contMDiff q.1).mdifferentiableAt (by simp)
  have := hc.push finrank_euclideanSpace_fin ⟨u, hu.isOpenEmbedding.continuous⟩ hq
    (hd.isInteriorPoint_of_surjective_mfderiv (hu.isPreserving.bijective_mfderiv q.1).2 hq) hd
    ((V.orientation.preservesAt_toOrientation_iff W.orientation q.1).2 (hu.isPreserving q))
      fun y hy => hu.injective hy
  rwa [← singularChainPush_comp] at this

namespace RibbonGraph

variable (Γ : RibbonGraph W)

theorem preimage_body : u ⁻¹' Γ.body = (Γ.comap hu).body := by
  ext w
  constructor
  · intro h
    obtain ⟨e, p, hp, h⟩ := mem_iUnion.1 h
    obtain ⟨e', -, h'⟩ := Γ.exists_thick_eq hu hp h
    exact mem_iUnion.2 ⟨e', p, hp, h'⟩
  · intro h
    obtain ⟨e, p, hp, rfl⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨_, p, hp, (Γ.apply_thick hu e hp).symm⟩

/-- The exterior of the graph on some components. -/
theorem preimage_exterior : u ⁻¹' Γ.exterior = (Γ.comap hu).exterior := by
  have h := hu.isOpenEmbedding
  rw [exterior, exterior, preimage_compl,
    h.isOpenMap.preimage_interior_eq_interior_preimage h.continuous, Γ.preimage_body hu]

/-- The end of an arc in the part is on a coupon in the part. -/
theorem exists_leg_of_comap {a : Fin (Γ.comap hu).arcs × Bool}
    (h : ∃ l : Γ.Leg, l.tip = Prod.map (fun r => (Γ.partArc (range u) r : Fin Γ.arcs)) id a) :
    ∃ l : (Γ.comap hu).Leg, l.tip = a := by
  rw [exists_leg_iff] at h ⊢
  contrapose! h
  exact (Γ.forall_notMem_partLegs_iff hu.isClopen_range a.1 a.2).1 h

end RibbonGraph

end

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}
  {M M' N N' L L' : ColouredSurface S φ} {U V : Set L.M} {U' V' : Set L'.M} {i : M.IsoOnto L U}
  {i' : M'.IsoOnto L' U'} {j : N.IsoOnto L V} {j' : N'.IsoOnto L' V'} {Q : ColouredCobordism L L'}

namespace ColouredCobordism.Piece

/-- A set is the disjoint union of two parts that are numbered. -/
theorem _root_.FurtherTheory.GraphHQFT.bijective_elim_of_equiv {α β δ : Type*} {p q : δ → Prop}
    (e : α ≃ {d // p d}) (e' : β ≃ {d // q d}) (h : ∀ d, q d ↔ ¬ p d) :
    Bijective (Sum.elim (fun r => (e r).1) fun r => (e' r).1) := by
  refine ⟨(Subtype.val_injective.comp e.injective).sumElim (Subtype.val_injective.comp e'.injective)
    fun r r' hr => (h _).1 (e' r').2 (hr ▸ (e r).2), fun d => ?_⟩
  by_cases hd : p d
  · exact ⟨.inl (e.symm ⟨d, hd⟩), congrArg Subtype.val (e.apply_symm_apply _)⟩
  · exact ⟨.inr (e'.symm ⟨d, (h d).2 hd⟩), congrArg Subtype.val (e'.apply_symm_apply _)⟩

section Flank

variable (A : Q.Piece i i') {g : Q.mapClass.Rep}

/-- The image of a side of an arc. -/
abbrev flank : (A.cob g).graph.Flank → Q.graph.Flank :=
  RibbonGraph.mapFlank fun r => Q.graph.partArc _ r

variable (B : Q.Piece j j') (h : IsCompl (range A.map) (range B.map))

include h

/-- A stratum is in the second piece if it is not in the first one. -/
theorem inPart_iff (e : Q.graph.Stratum) :
    Q.graph.InPart (range B.map) e ↔ ¬ Q.graph.InPart (range A.map) e := by
  have hp : ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ box := by norm_num [box]
  rw [← Q.graph.thick_mem_iff A.isInclusion.isClopen_range hp,
    ← Q.graph.thick_mem_iff B.isInclusion.isClopen_range hp, ← mem_compl_iff, h.compl_eq]

/-- The arcs of the graph are those of two complementary pieces. -/
theorem bijective_arc : Bijective (Sum.elim (fun r => (Q.graph.partArc (range A.map) r).1)
    fun r => (Q.graph.partArc (range B.map) r).1) :=
  bijective_elim_of_equiv _ _ fun _ => A.inPart_iff B h _

/-- The coupons of the graph are those of two complementary pieces. -/
theorem bijective_coupon : Bijective (Sum.elim (fun c => (Q.graph.partCoupon (range A.map) c).1)
    fun c => (Q.graph.partCoupon (range B.map) c).1) :=
  bijective_elim_of_equiv _ _ fun _ => A.inPart_iff B h _

end Flank

variable (A : Q.Piece i i') (B : Q.Piece j j') (h : IsCompl (range A.map) (range B.map))
  {a : Frame M} {a' : Frame M'} {b : Frame N} {b' : Frame N'} {f : Frame L} {f' : Frame L'}
  (ha : a.IsPart i f) (ha' : a'.IsPart i' f') (hb : b.IsPart j f) (hb' : b'.IsPart j' f')
  {d : Q.Choice f f'} (hd : d.strips = .refl _)

include hd in
/-- The triangles of the sheets of a piece. -/
theorem sheet_flank (c : (A.cob d.map).graph.Flank × Bool) (q : stdSimplex ℝ (Fin 3)) :
    d.sheet (A.flank c.1, c.2) q = A.map ((A.choice ha ha' d).sheet c q) := by
  let F := (Q.withMap d.map).toMappedGraph.comapEmbedding A.isInclusion
  rw [Choice.sheet, hd]
  exact RibbonGraph.face_mapFlank F.legs_eq F.arc_eq F.coupon_eq
    (fun _ => Q.graph.exists_leg_of_comap A.isInclusion) c.1 rfl c.2 q

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [PivotalCategoryB γ.GCentre] {R : Reps k γ}

/-- **The exterior of the graph on a piece** is a part. -/
def regionPart (hA : (A.choice ha ha' d).region.IsRegular) :
    (A.choice ha ha' d).region.Part d.region φ :=
  .ofEq (Q := (A.choice ha ha' d).region) (P := d.region) A.map
    A.isInclusion.isOpenEmbedding.continuous.continuousOn A.isInclusion.injective.injOn
    (fun _ hq => (Q.graph.preimage_exterior A.isInclusion).superset hq)
    (fun q hq _ => A.isInclusion.isLocalCycleAt (hA.inner_subset ⟨q.2, hq⟩))
    (fun q _ h h' => h ((Q.graph.mem_support_comap_iff A.isInclusion q).2 h')) (fun _ => rfl)
    fun _ _ _ _ => .refl _

include hd in
/-- The triangles on a piece. -/
theorem exists_face (hi : ∀ t, ∃ t', ∀ q, f.tri t' q = i.toFun (a.tri t q))
    (hi' : ∀ t, ∃ t', ∀ q, f'.tri t' q = i'.toFun (a'.tri t q)) :
    ∀ n : (A.choice ha ha' d).region.Index, ∃ m, ∀ q,
      d.region.face m q = A.map ((A.choice ha ha' d).region.face n q) := by
  rintro (c | t | t)
  · exact ⟨.inl (A.flank c.1, c.2), A.sheet_flank ha ha' hd c⟩
  · obtain ⟨t', ht⟩ := hi t
    exact ⟨.inr (.inl t'), fun q => (congrArg Q.source.toFun (ht q)).trans (A.map_source _).symm⟩
  · obtain ⟨t', ht⟩ := hi' t
    exact ⟨.inr (.inr t'), fun q => (congrArg Q.target.toFun (ht q)).trans (A.map_target _).symm⟩

open FurtherTheorems.GraphHQFT.Colouring in
/-- **The exterior of the graph** is glued from those of two complementary pieces. -/
def gluing (hA : (A.choice ha ha' d).region.IsRegular) (hB : (B.choice hb hb' d).region.IsRegular)
    {s : a.State R} {s' : a'.State R} {t : b.State R} {t' : b'.State R} {r : f.State R}
    {r' : f'.State R} (hr : IsUnion i.toFun j.toFun s.1 t.1 r.1)
    (hr' : IsUnion i'.toFun j'.toFun s'.1 t'.1 r'.1) :
    Region.Gluing (A.choice ha ha' d).region (B.choice hb hb' d).region d.region φ where
  left := A.regionPart ha ha' hA
  right := B.regionPart hb hb' hB
  carrier_subset q hq := by
    rcases h.codisjoint.top_le (mem_univ q) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact .inl ⟨q, (Q.graph.preimage_exterior A.isInclusion).subset hq, rfl⟩
    · exact .inr ⟨q, (Q.graph.preimage_exterior B.isInclusion).subset hq, rfl⟩
  Common := Empty
  first := Empty.elim
  second := Empty.elim
  injective_first := fun c => c.elim
  injective_second := fun c => c.elim
  face_eq c := c.elim
  exists_of_eq q₀ _ q₁ _ e :=
    absurd e (h.disjoint.ne_of_mem (mem_range_self q₀) (mem_range_self q₁))
  exists_left n _ := A.exists_face ha ha' hd (fun t => (hr.exists_left t).imp fun _ h => h.1)
    (fun t => (hr'.exists_left t).imp fun _ h => h.1) n
  exists_right n _ := B.exists_face hb hb' hd (fun t => (hr.exists_right t).imp fun _ h => h.1)
    (fun t => (hr'.exists_right t).imp fun _ h => h.1) n
  face_cases := by
    suffices H : ∀ m, (∃ n, ∀ q, d.region.face m q = A.map ((A.choice ha ha' d).region.face n q)) ∨
        ∃ n, ∀ q, d.region.face m q = B.map ((B.choice hb hb' d).region.face n q) from
      fun m => (H m).imp (fun ⟨n, h⟩ => ⟨n, fun ⟨c, _⟩ => c.elim, h⟩) fun ⟨n, h⟩ =>
        ⟨n, fun ⟨c, _⟩ => c.elim, h⟩
    rintro (⟨c, n⟩ | t | t)
    · obtain ⟨⟨r, e⟩, o⟩ := c
      obtain ⟨r | r, rfl⟩ := (A.bijective_arc B h).2 r
      · exact .inl ⟨.inl (((r, e), o), n), A.sheet_flank ha ha' hd (((r, e), o), n)⟩
      · exact .inr ⟨.inl (((r, e), o), n), B.sheet_flank hb hb' hd (((r, e), o), n)⟩
    · exact (hr.match_or t).imp (fun ⟨t', h⟩ => ⟨.inr (.inl t'), fun q =>
        (congrArg Q.source.toFun (h.1 q)).trans (A.map_source _).symm⟩) fun ⟨t', h⟩ =>
          ⟨.inr (.inl t'), fun q => (congrArg Q.source.toFun (h.1 q)).trans (B.map_source _).symm⟩
    · exact (hr'.match_or t).imp (fun ⟨t', h⟩ => ⟨.inr (.inr t'), fun q =>
        (congrArg Q.target.toFun (h.1 q)).trans (A.map_target _).symm⟩) fun ⟨t', h⟩ =>
          ⟨.inr (.inr t'), fun q => (congrArg Q.target.toFun (h.1 q)).trans (B.map_target _).symm⟩

end ColouredCobordism.Piece

end FurtherTheory.GraphHQFT

end
