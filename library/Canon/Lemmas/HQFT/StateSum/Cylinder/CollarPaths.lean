/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Cylinder.CollarTriangulation
import Canon.Lemmas.HQFT.StateSum.Degree

/-!
# Paths at the vertices of the collar of a marked surface

A vertex of the collar lies over a point of the simplex that carries it; the straight segment from
there to the foot of the vertex, followed by the path of the mark, is a path to the base point.
With these paths the degree of an edge of the collar is that of the feet of its ends.

## Main definitions

* `HQFT.StateSum.Mark.collarPath`

## Main results

* `HQFT.StateSum.Mark.edgeDegree_collarPath`: the degrees.
* `HQFT.StateSum.Mark.collarPath_homotopic`: at the two ends the paths are those of the mark.
-/

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex.CollarVertex
open PreAbstractSimplicialComplex (CollarVertex)
open InstantonFloer Manifold Manifold.ProdOverHalfSpace
open scoped Manifold

universe u w' v'

noncomputable section

namespace PreAbstractSimplicialComplex.CollarVertex

/-- The foot of a vertex lies in its carrier. -/
theorem foot_mem_carrier {U : Type*} [LinearOrder U] :
    ∀ a : CollarVertex U U, a.foot ∈ a.carrier
  | top v => Finset.mem_singleton_self v
  | bottom v => Finset.mem_singleton_self v
  | centre σ => σ.1.min'_mem σ.2

end PreAbstractSimplicialComplex.CollarVertex

namespace HQFT.StateSum

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- Paths extended backwards along paths in the space give the holonomy of the composite. -/
theorem holonomy_map_trans {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)
    {N : Type*} [TopologicalSpace N] (g : C(N, X)) {a b a' b' : N} (γa : Path (g a') x)
    (γb : Path (g b') x) (qa : Path a a') (qb : Path b b') (p : Path a b) :
    holonomy φ g ((qa.map g.continuous).trans γa) ((qb.map g.continuous).trans γb) p =
      holonomy φ g γa γb ((qa.symm.trans p).trans qb) := by
  refine congrArg φ (concatMk_congr (Path.Homotopic.Quotient.eq.1 ?_))
  simp only [Path.trans_symm, Path.map_symm, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]

variable {M : XManifold.{u} X x 2} (m : Mark x M)

/-- The carrier of a vertex of the collar is the simplex below it. -/
theorem Mark.collarBase_singleton (i : Fin m.collarTriangulation.numVertices) :
    m.collarBase {i} = (m.T.complex.collarVertex i).carrier := by
  simp [Mark.collarBase]

/-- The segment from the point below a vertex of the collar to its foot. -/
def Mark.footPath (i : Fin m.collarTriangulation.numVertices) :
    Path (m.T.complex.collarHomeomorph (m.collarTriangulation.complex.vertex i)).2
      (m.T.complex.vertex (m.T.complex.collarVertex i).foot) :=
  m.T.complex.linePath _ _ fun t => by
    refine closedFace_subset_realization _ (m.T.complex.carrier_collarVertex_mem i) ?_
    refine convex_closedFace _ ?_ ?_ (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
    · rw [← m.collarBase_singleton i]
      exact (m.mapsTo_collarBase {i} (by
        rw [coe_vertex]
        exact single_mem_closedFace (Finset.mem_singleton_self i))).2
    · rw [coe_vertex]
      exact single_mem_closedFace (foot_mem_carrier _)

theorem Mark.footPath_mem (i : Fin m.collarTriangulation.numVertices) (t : unitInterval) :
    (m.footPath i t : Fin m.T.numVertices → ℝ) ∈
      closedFace (m.T.complex.collarVertex i).carrier := by
  refine convex_closedFace _ ?_ ?_ (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
  · rw [← m.collarBase_singleton i]
    exact (m.mapsTo_collarBase {i} (by
      rw [coe_vertex]
      exact single_mem_closedFace (Finset.mem_singleton_self i))).2
  · rw [coe_vertex]
    exact single_mem_closedFace (foot_mem_carrier _)

/-- The path at a vertex of the collar: to the foot in the simplex that carries the vertex, then
the path of the mark. -/
def Mark.collarPath (i : Fin m.collarTriangulation.numVertices) :
    Path (M.cylinderCobordism.charMap (m.collarTriangulation.vertex i)) x :=
  (((m.footPath i).map m.T.toHomeomorph.continuous).map M.charMap.continuous).trans
    (m.path (m.T.complex.collarVertex i).foot)

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- **The degree of an edge of the collar is that of the feet of its ends.** -/
theorem Mark.edgeDegree_collarPath {i j : Fin m.collarTriangulation.numVertices}
    (h : {i, j} ∈ m.collarTriangulation.complex.faces) :
    edgeDegree φ m.collarTriangulation M.cylinderCobordism.charMap m.collarPath i j =
      m.collarDeg φ (m.T.complex.collarVertex i) (m.T.complex.collarVertex j) := by
  set a := m.T.complex.collarVertex i
  set b := m.T.complex.collarVertex j
  set σ := m.collarBase {i, j} with hσ
  have hσmem : σ ∈ m.T.complex.faces := m.collarBase_mem h
  have ha : a.carrier ⊆ σ := Finset.subset_biUnion_of_mem carrier
    (Finset.mem_image_of_mem _ (Finset.mem_insert_self i {j}))
  have hb : b.carrier ⊆ σ := Finset.subset_biUnion_of_mem carrier
    (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)))
  have hf : {a.foot, b.foot} ∈ m.T.complex.faces :=
    m.T.down_closed _ hσmem _ (Finset.insert_subset (ha (foot_mem_carrier a))
      (Finset.singleton_subset_iff.2 (hb (foot_mem_carrier b)))) (Finset.insert_nonempty _ _)
  -- the edge seen on the surface, as a path of the realisation
  let e : Path (m.T.complex.collarHomeomorph (m.collarTriangulation.complex.vertex i)).2
      (m.T.complex.collarHomeomorph (m.collarTriangulation.complex.vertex j)).2 :=
    (m.collarTriangulation.complex.linePath (m.collarTriangulation.complex.vertex i)
      (m.collarTriangulation.complex.vertex j)
      (m.collarTriangulation.segment_vertex_mem_realization h)).map
      (continuous_snd.comp m.T.complex.collarHomeomorph.continuous)
  have he : ∀ t, (e t : Fin m.T.numVertices → ℝ) ∈ closedFace σ := fun t => by
    refine (m.mapsTo_collarBase {i, j} ?_).2
    rw [linePath_apply, coe_vertex, coe_vertex]
    exact convex_closedFace _ (single_mem_closedFace (Finset.mem_insert_self i {j}))
      (single_mem_closedFace (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)))
      (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
  have hline := m.T.complex.homotopic_of_mem_closedFace hσmem
    (((m.footPath i).symm.trans e).trans (m.footPath j))
    (m.T.complex.linePath (m.T.complex.vertex a.foot) (m.T.complex.vertex b.foot)
      (m.T.segment_vertex_mem_realization hf))
    (fun t => by
      rw [Path.trans_apply]
      split_ifs
      · rw [Path.trans_apply]
        split_ifs
        · rw [Path.symm_apply]
          exact closedFace_mono ha (m.footPath_mem i _)
        · exact he _
      · exact closedFace_mono hb (m.footPath_mem j _))
    (fun t => by
      rw [linePath_apply, coe_vertex, coe_vertex]
      exact convex_closedFace _ (single_mem_closedFace (ha (foot_mem_carrier a)))
        (single_mem_closedFace (hb (foot_mem_carrier b)))
        (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _))
  have hsame : edgeDegree φ m.collarTriangulation M.cylinderCobordism.charMap m.collarPath i j =
      m.deg φ a.foot b.foot := by
    refine (edgeDegree_of_mem φ _ _ _ h).trans
      (Eq.trans ?_ (edgeDegree_of_mem φ _ _ _ hf).symm)
    refine congrArg _ (Eq.trans ?_ (holonomy_congr φ M.charMap (.refl _) (.refl _)
      ((hline.map ⟨m.T.toHomeomorph, m.T.toHomeomorph.continuous⟩))))
    show holonomy φ M.charMap (m.collarPath i) (m.collarPath j)
      (e.map m.T.toHomeomorph.continuous) = _
    refine (holonomy_map_trans φ M.charMap _ _ _ _ _).trans ?_
    simp only [Path.map_trans]
    rfl
  rw [hsame, Mark.collarDeg]
  split_ifs with hfoot
  · rw [hfoot, Mark.deg, edgeDegree_self]
  · rfl

/-- At a vertex of one of the ends the path is that of the mark. -/
theorem Mark.collarPath_homotopic {i : Fin m.collarTriangulation.numVertices}
    {v : Fin m.T.numVertices} (hcar : (m.T.complex.collarVertex i).carrier = {v}) :
    ∃ h : M.charMap (m.T.vertex v) =
        M.cylinderCobordism.charMap (m.collarTriangulation.vertex i),
      ((m.collarPath i).cast h rfl).Homotopic (m.path v) := by
  obtain rfl : (m.T.complex.collarVertex i).foot = v :=
    Finset.mem_singleton.1 (hcar ▸ foot_mem_carrier _)
  have hconst : ∀ t, m.footPath i t = m.T.complex.vertex (m.T.complex.collarVertex i).foot := by
    intro t
    refine Subtype.ext (funext fun u => ?_)
    have hy := m.footPath_mem i t
    rw [hcar] at hy
    rw [coe_vertex, Pi.single_apply]
    split_ifs with hu
    · subst hu
      exact (Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
        fun w _ hw => hy.2 w (by simpa using hw)).symm.trans hy.1.2
    · exact hy.2 u (by simpa using hu)
  have h : M.charMap (m.T.vertex (m.T.complex.collarVertex i).foot) =
      M.cylinderCobordism.charMap (m.collarTriangulation.vertex i) :=
    congrArg (fun y => M.charMap (m.T.toHomeomorph y))
      ((hconst 0).symm.trans (m.footPath i).source)
  refine ⟨h, ?_⟩
  have hrefl : (((m.footPath i).map m.T.toHomeomorph.continuous).map M.charMap.continuous).cast
      h rfl = Path.refl _ :=
    Path.ext (funext fun t => congrArg (fun y => M.charMap (m.T.toHomeomorph y)) (hconst t))
  have hc : (m.collarPath i).cast h rfl =
      ((((m.footPath i).map m.T.toHomeomorph.continuous).map M.charMap.continuous).cast
        h rfl).trans (m.path (m.T.complex.collarVertex i).foot) :=
    Path.ext rfl
  rw [hc, hrefl]
  exact Path.Homotopic.refl_trans _

end HQFT.StateSum

end
