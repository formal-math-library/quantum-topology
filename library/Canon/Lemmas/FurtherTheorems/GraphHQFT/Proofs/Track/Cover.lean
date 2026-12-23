/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.LoopsLens
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Rim
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Signs
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.SlitSide
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.Corner
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.GraphWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Push
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Track.Double

/-!
# The doubles of the pages of coupons over the boundary of the exterior

The double of the page of a coupon goes onto its two sheets.  The doubles of all coupons cover the
boundary of the exterior of a graph with cut arcs off the triangles on the boundary of the manifold.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.sheetDouble`: the double of the page of a coupon on its sheets.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.lensPlace`: this double on the boundary of a model.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.sheetDouble_eq_cases`: where the doubles meet.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.isLensCover`: they cover the boundary of the exterior.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.exists_faceMapping_onModel`: the signs of a system on
  their triangles.
-/

open Set Function CategoryTheory TensorCat DefectTQFT DefectTQFT.SurgeryHQFT HQFT
open FieldTheoryResults.CutExterior FieldTheoryResults.PinchCollar FieldTheoryResults.RimSystem
open DefectTQFT.SurgeryHQFT.OpenBook FurtherProofs.HQFTComparison
open FieldTheoryResults.Orbifold (faceMapping)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

namespace CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

/-- The pattern of the double of the page of a coupon. -/
abbrev doublePattern (c : Fin Γ.coupons) : Pattern (wholeSegment (Γ.size_pos c)).DoublePoint :=
  (wholeSegment (Γ.size_pos c)).doublePattern []

/-- **The double of the page of a coupon** on its sheets. -/
def sheetDouble (c : Fin Γ.coupons) : C((wholeSegment (Γ.size_pos c)).DoublePoint, W.W) :=
  doubleMap _ (Γ.sheet c) fun _ h => Γ.sheet_eq_of_ramp c false true h

theorem sheetDouble_sheet (c : Fin Γ.coupons) (e : Bool)
    (x : {x : page (Γ.size c) //
      (wholeSegment (Γ.size_pos c)).gauge ((wholeSegment (Γ.size_pos c)).coord x) ≤ 1}) :
    Γ.sheetDouble c ((wholeSegment (Γ.size_pos c)).sheet e x) =
      Γ.sheet c (!e) (segmentPlace (Γ.size_pos c) x) :=
  doubleMap_sheet _ _ _ e x

theorem sheetDouble_doublePoint (c : Fin Γ.coupons) (b : Bool) (z : couponPage (Γ.size c)) :
    Γ.sheetDouble c (doublePoint (Γ.size_pos c) b z) = Γ.sheet c b z := by
  rw [doublePoint, sheetDouble_sheet, Bool.not_not]
  exact congrArg _ ((pageEquiv (Γ.size_pos c)).apply_symm_apply z)

/-- The triangles of the double go onto the sheets. -/
theorem sheetDouble_doubleTri (x : Γ.Cell) (q : stdSimplex ℝ (Fin 3)) :
    Γ.sheetDouble x.1 ((wholeSegment (Γ.size_pos x.1)).doubleTri []
      (cellPlace (Γ.size_pos x.1) x.2.2.1 x.2.2.2, !x.2.1) q) = Γ.cellFace x q := by
  rw [← doublePoint_stdFace, sheetDouble_doublePoint]
  rfl

/-- **Off the slits the doubles are embedded.** -/
theorem sheetDouble_eq_cases {c c' : Fin Γ.coupons}
    {z : (wholeSegment (Γ.size_pos c)).DoublePoint}
    {z' : (wholeSegment (Γ.size_pos c')).DoublePoint}
    (h : Γ.sheetDouble c z = Γ.sheetDouble c' z') :
    (⟨c, z⟩ : Σ c, (wholeSegment (Γ.size_pos c)).DoublePoint) = ⟨c', z'⟩ ∨
      (Γ.doublePattern c).moved z = 0 ∧ (Γ.doublePattern c').moved z' = 0 := by
  obtain ⟨e, x, rfl⟩ := exists_eq_sheet _ z
  obtain ⟨e', x', rfl⟩ := exists_eq_sheet _ z'
  rw [sheetDouble_sheet, sheetDouble_sheet] at h
  rcases Γ.sheet_eq_sheet h with ⟨rfl, hz, hb⟩ | ⟨j, j', hn, ho, -⟩
  · obtain rfl := segmentPlace_injective _ hz
    rw [(Segment.sheet_eq_iff _).2 ⟨rfl, hb.imp Bool.not_inj_iff.1
      (couponRamp_segmentPlace_eq_zero_iff _ _).1⟩]
    exact .inl rfl
  · exact .inr ⟨moved_sheet_eq_zero _ hn, moved_sheet_eq_zero _ (ho ▸ hn)⟩

/-- Over the boundary of the manifold the double has no thickness. -/
theorem moved_eq_zero_of_mem_boundary {c : Fin Γ.coupons}
    {z : (wholeSegment (Γ.size_pos c)).DoublePoint}
    (h : Γ.sheetDouble c z ∈ (𝓡∂ (2 + 1)).boundary W.W) : (Γ.doublePattern c).moved z = 0 := by
  obtain ⟨e, x, rfl⟩ := exists_eq_sheet _ z
  rw [sheetDouble_sheet] at h
  obtain ⟨j, hj, -⟩ := Γ.sheet_mem_boundary_iff.1 h
  exact moved_sheet_eq_zero _ hj

/-- Every point of the doubles is on a triangle. -/
theorem exists_cellFace_eq (c : Fin Γ.coupons) (z : (wholeSegment (Γ.size_pos c)).DoublePoint) :
    ∃ i q, Γ.cellFace i q = Γ.sheetDouble c z := by
  obtain ⟨e, x, rfl⟩ := exists_eq_sheet _ z
  obtain ⟨i, q, hq⟩ := exists_stdFace_eq (Γ.size_pos c) (segmentPlace (Γ.size_pos c) x).2
  obtain ⟨j, m, rfl⟩ := exists_cellTriangle_eq i
  exact ⟨⟨c, !e, j, m⟩, q, (congrArg (Γ.sheet c !e) (Subtype.ext hq)).trans
    (Γ.sheetDouble_sheet c e x).symm⟩

/-- The bottom and the top of the double of the page of a coupon. -/
theorem sheetDouble_doublePole (c : Fin Γ.coupons) (v : Bool) :
    Γ.sheetDouble c (doublePole (wholeSegment (Γ.size_pos c)) [] v) = Γ.corner (.inl (c, v)) := by
  refine (Γ.sheetDouble_doubleTri ⟨c, false, ⟨0, Γ.size_pos c⟩, 0⟩ _).trans
    ((Γ.cellFace_vertex _ _).trans (congrArg Γ.corner ?_))
  cases v <;> rfl

/-- The slit of a strand as that of one of its ends. -/
theorem slitSide_strand (a : Γ.Arc) (e u : Bool) :
    Γ.slitSide (Γ.strand a e).1.1 (Γ.strand a e).1.2 u = Γ.slitSide a e u := by
  rw [strand]
  split_ifs with h
  · rfl
  · cases e
    · rfl
    · exact (Γ.slitSide_of_notMem h u).symm

/-- The middle of the upper or lower half of a slit on the double. -/
theorem slitSide_sideArc (c : Fin Γ.coupons) (b u : Bool) (j : Fin (Γ.size c)) :
    Γ.slitSide (Γ.sideArc c b j) b u = Γ.sheetDouble c
      ((wholeSegment (Γ.size_pos c)).innerSide [] ((j, .inl u), !b) (bif u then 2 else 0)).1.1 := by
  have h : Γ.foot (Γ.sideArc c b j) b = ⟨c, j⟩ := Γ.foot_sideArc c b j
  have key : ∀ m, cellKind m = .inl u → ∀ l l' : Fin 3,
      (bif u then 2 else 0 : Fin 3).succAbove 0 = l →
      (bif u then 2 else 0 : Fin 3).succAbove 1 = l' →
      Γ.cellSide ⟨c, b, j, m⟩ l l' = Γ.sheetDouble c
        ((wholeSegment (Γ.size_pos c)).innerSide [] ((j, .inl u), !b)
          (bif u then 2 else 0)).1.1 := by
    rintro m hm _ _ rfl rfl
    rw [CutGraph.cellSide, ← map_barycenter_side, ← Γ.sheetDouble_doubleTri, cellPlace, hm]
    rfl
  rw [slitSide, h]
  cases u
  · exact key 2 rfl 1 2 rfl rfl
  · exact key 1 rfl 0 1 rfl rfl

end CutGraph

namespace ColouredCutGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {P : ColouredCutGraph S φ}
  {I : Type} {f : I → C(stdSimplex ℝ (Fin 3), P.space.W)} {η : ∀ q, Path (P.map q) x}

theorem sheetDouble_mem_rim (c : Fin P.graph.coupons)
    (z : (wholeSegment (P.graph.size_pos c)).DoublePoint) :
    P.graph.sheetDouble c z ∈ (P.region f η).rim := by
  obtain ⟨i, q, h⟩ := P.graph.exists_cellFace_eq c z
  exact mem_iUnion.2 ⟨.inl i, q, h⟩

variable (D : (P.region f η).Model)

/-- The double of the page of a coupon on the incoming end of a model of the exterior. -/
def lensPlace (c : Fin P.graph.coupons) : C((wholeSegment (P.graph.size_pos c)).DoublePoint,
    (toClosedSurface D.bare.xBase₀).carrier) :=
  (D.endHomeomorph.symm : C((P.region f η).rim, _)).comp
    ⟨fun z => ⟨P.graph.sheetDouble c z, sheetDouble_mem_rim c z⟩,
      (P.graph.sheetDouble c).continuous.subtype_mk _⟩

theorem place_lensPlace (c : Fin P.graph.coupons)
    (z : (wholeSegment (P.graph.size_pos c)).DoublePoint) :
    D.place (D.bordism.inEnd (lensPlace D c z)) = P.graph.sheetDouble c z :=
  congrArg Subtype.val (D.endHomeomorph.apply_symm_apply _)

/-- **The doubles of the pages cover the boundary of the exterior** off the triangles on the
boundary of the manifold. -/
theorem isLensCover [Finite I] (hf : ∀ i q, f i q ∈ (𝓡∂ (2 + 1)).boundary P.space.W) :
    IsLensCover P.graph.doublePattern (lensPlace D)
      {y | D.place (D.bordism.inEnd y) ∈ ⋃ i, range (f i)} where
  isClosed := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (f i).continuous).isClosed).preimage
      (D.place.continuous.comp D.bordism.inEnd.continuous)
  cover y hy := by
    obtain ⟨i | i, q, h⟩ := mem_iUnion.1 (D.endHomeomorph y).2
    · refine ⟨i.1, _, D.endHomeomorph.injective (Subtype.ext ((place_lensPlace D i.1 _).trans
        ((P.graph.sheetDouble_doubleTri i q).trans h)))⟩
    · exact (hy (mem_iUnion.2 ⟨i, q, h⟩ :
        D.place (D.bordism.inEnd y) ∈ ⋃ i, range (f i))).elim
  moved_eq_zero c z h := by
    obtain ⟨i, q, h⟩ := mem_iUnion.1 h
    rw [place_lensPlace] at h
    exact P.graph.moved_eq_zero_of_mem_boundary (h ▸ hf i q)
  eq_or_moved c z c' z' h := P.graph.sheetDouble_eq_cases <| by
    rw [← place_lensPlace D, ← place_lensPlace D, h]

section Depth

variable {D : (P.region f η).Model} {δ : C((toClosedSurface D.bare.xBase₀).carrier, ℝ)}
  (hδ : IsLensDepth P.graph.doublePattern (lensPlace D)
    {y | D.place (D.bordism.inEnd y) ∈ ⋃ i, range (f i)} δ)

include hδ

/-- The bottom and the top of a coupon have depth. -/
theorem corner_ne_of_depth {y : (toClosedSurface D.bare.xBase₀).carrier} (hy : δ y = 0)
    (p : Fin P.graph.coupons × Bool) :
    P.graph.corner (.inl p) ≠ D.place (D.bordism.inEnd y) := by
  obtain ⟨c, v⟩ := p
  intro h
  obtain rfl : y = lensPlace D c (doublePole (wholeSegment (P.graph.size_pos c)) [] v) :=
    D.endHomeomorph.injective (Subtype.ext (h.symm.trans
      ((P.graph.sheetDouble_doublePole c v).symm.trans (place_lensPlace D c _).symm)))
  rw [hδ.eq, moved_doublePole] at hy
  norm_num at hy

/-- The triangles on the boundary of the manifold have no depth. -/
theorem exists_mem_lensRest (i : I) (q : stdSimplex ℝ (Fin 3)) :
    ∃ w ∈ lensRest D.bordism δ, D.place w = f i q := by
  let y := D.endHomeomorph.symm ⟨f i q, mem_iUnion.2 ⟨.inr i, mem_range_self q⟩⟩
  have hy : D.place (D.bordism.inEnd y) = f i q :=
    congrArg Subtype.val (D.endHomeomorph.apply_symm_apply _)
  exact ⟨_, .inl ⟨y, hδ.eq_zero y (mem_iUnion.2 ⟨i, q, hy.symm⟩), rfl⟩, hy⟩

/-- The slits have no depth. -/
theorem exists_slitSide_mem_lensRest (r : P.graph.Strand) (u : Bool) :
    ∃ w ∈ lensRest D.bordism δ, D.place w = P.graph.slitSide r.1.1 r.1.2 u := by
  have h := P.graph.slitSide_sideArc (P.graph.foot r.1.1 r.1.2).1 r.1.2 u
    (P.graph.foot r.1.1 r.1.2).2
  rw [P.graph.sideArc_foot] at h
  refine ⟨_, .inl ⟨lensPlace D _ _, ?_, rfl⟩, (place_lensPlace D _ _).trans h.symm⟩
  show δ _ = 0
  rw [hδ.eq, div_eq_zero_iff]
  refine .inl (((wholeSegment _).moved_doubleTri [] ((_, .inl u), _) _).trans ?_)
  have h0 := stdSimplex.map_succAbove_apply_self (bif u then 2 else 0 : Fin 3)
    (stdSimplex.barycenter : stdSimplex ℝ (Fin 2))
  cases u <;> simp [Segment.cellCorner] at h0 ⊢ <;> exact h0

variable (A : (P.region f η).System φ)

/-- The free faces of a system on the model are on the doubles, or have no depth. -/
theorem faceMapping_onModel_cases {a : Fin (A.onModel D).card × Fin 4}
    (ha : (A.onModel D).mate a = none) :
    (∀ q, faceMapping (A.onModel D) a q ∈ lensRest D.bordism δ) ∨
      ∃ c i, ∀ q, faceMapping (A.onModel D) a q =
        D.bordism.inEnd (lensPlace D c ((P.graph.doublePattern c).tri i q)) := by
  obtain ⟨i | i, hi⟩ := (A.mem_freeFaces_onModel D _).1 ⟨a, ha, rfl⟩
  · refine .inr ⟨i.1, (wholeSegment (P.graph.size_pos i.1)).doubleIndex
      (cellPlace (P.graph.size_pos i.1) i.2.2.1 i.2.2.2, !i.2.1), fun q => D.injective_place ?_⟩
    rw [place_lensPlace, Segment.doublePattern_tri]
    exact (hi q).trans (P.graph.sheetDouble_doubleTri i q).symm
  · refine .inl fun q => ?_
    obtain ⟨w, hw, h⟩ := exists_mem_lensRest hδ i q
    exact D.injective_place (h.trans (hi q).symm) ▸ hw

omit hδ in
/-- **The doubles lie on the boundary of a model with the signs of a system.** -/
theorem exists_faceMapping_onModel (hP : (P.region f η).IsRegular) (c : Fin P.graph.coupons)
    (d : (wholeSegment (P.graph.size_pos c)).Cell × Bool) : ∃ a, (A.onModel D).mate a = none ∧
      (∀ q, faceMapping (A.onModel D) a q = D.bordism.inEnd
        (lensPlace D c ((wholeSegment (P.graph.size_pos c)).doubleTri [] d q))) ∧
      (A.onModel D).outgoing a = (wholeSegment (P.graph.size_pos c)).cellPositive d := by
  obtain ⟨⟨i, κ⟩, b⟩ := d
  obtain ⟨l, rfl⟩ := cellKind.surjective κ
  obtain ⟨a, ha, hq⟩ := A.exists_faceMapping_eq hP.isProper (.inl ⟨c, !b, i, l⟩)
  refine ⟨a, ha, fun q => D.injective_place ?_, ?_⟩
  · rw [place_lensPlace]
    refine (A.place_toModel D _).trans ((hq q).trans ?_)
    exact (P.graph.sheetDouble_doubleTri ⟨c, !b, i, l⟩ q).symm.trans (by rw [Bool.not_not]; rfl)
  · refine (outgoing_cellFace P A c (!b) i l ha hq).trans ?_
    fin_cases l <;> cases b <;> rfl

end Depth

end ColouredCutGraph

end FurtherTheorems.GraphHQFT

end
