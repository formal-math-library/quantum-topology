/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Block
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Orientation

/-!
# The orientation of the tetrahedron beneath the triangles

If the tetrahedron beneath some triangles of a region continues an oriented system of the region
with the opposite sign at one of them, it is oriented as well.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Fold.isLocalCycleAt`: the chain of the tetrahedron is a
  local cycle.
-/

open Function Set DefectTQFT HQFT DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem FieldTheoryResults.RimSystem
  AlgebraicTopology Manifold Module
open FieldTheoryResults.Orbifold (faceMapping)
open scoped Manifold

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The inner points of a tetrahedron are connected. -/
theorem isPreconnected_inner_stdSimplex :
    IsPreconnected {y : stdSimplex ℝ (Fin 4) | ∀ i, 0 < y i} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  refine Convex.isPreconnected ?_
  rw [show Subtype.val '' {y : stdSimplex ℝ (Fin 4) | ∀ i, 0 < y i} =
    stdSimplex ℝ (Fin 4) ∩ ⋂ i, {v : Fin 4 → ℝ | 0 < v i} from ?_]
  · exact (convex_stdSimplex ℝ (Fin 4)).inter
      (convex_iInter fun i => convex_halfSpace_gt (LinearMap.proj i).isLinear 0)
  · ext v
    simp only [mem_image, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun ⟨y, hy, h⟩ => h ▸ ⟨y.2, hy⟩, fun ⟨hv, h⟩ => ⟨⟨v, hv⟩, h, rfl⟩⟩

namespace Region.Fold

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {ι : Type}
  {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)} {h : P.Fold f} (F : h.Filling) (D : P.Model)
  {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}

/-- The tetrahedron meets the triangles of the region in its new sides. -/
theorem place_mem_iff {y : stdSimplex ℝ (Fin 4)} :
    h.place D y ∈ P.rim ↔ ∃ i, 0 < h.slant.coord i ∧ y i = 0 := by
  rw [place_apply, D.place_collar_mem_iff, halfLineCoord_mk_of_nonneg (h.div_nonneg_length y),
    div_eq_zero_iff, Slant.height_eq_zero_iff, or_iff_left]
  linarith [Slant.length_nonneg (w := h.slant) (y := y)]

/-- The pushed region meets the tetrahedron in its old sides. -/
theorem Filling.exists_eq_zero (hP : P.IsProper) {p : P.around.W} (hp : p ∈ P.carrier)
    {y : stdSimplex ℝ (Fin 4)} (e : D.push F.depth p = h.place D y) :
    ∃ i, h.slant.coord i < 0 ∧ y i = 0 := by
  obtain ⟨i, q, rfl⟩ := F.exists_face_eq D hP hp e
  rw [← F.place_old] at e
  exact ⟨i, i.2, h.injective_place D e ▸ tetraSide_apply_self _ q⟩

/-- **The inner points of the tetrahedron** are what the push leaves of those of the region. -/
theorem Filling.image_inner (hP : P.IsProper) : h.place D '' {y | ∀ i, 0 < y i} =
    (P.carrier \ P.rim) \ D.push F.depth '' P.carrier := by
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨h.range_place_subset D (mem_range_self y), fun hr => ?_⟩, fun ⟨p, hp, e⟩ => ?_⟩
    · obtain ⟨i, -, hi⟩ := (h.place_mem_iff D).1 hr
      exact (hy i).ne' hi
    · obtain ⟨i, -, hi⟩ := F.exists_eq_zero D hP hp e
      exact (hy i).ne' hi
  · rintro ⟨⟨hw, hr⟩, hp⟩
    obtain ⟨y, rfl⟩ := (F.carrier_subset D hw).resolve_left hp
    refine ⟨y, fun i => (y.2.1 i).lt_of_ne' fun hi => ?_, rfl⟩
    rcases (h.slant.coord_ne i).lt_or_gt with hs | hs
    · obtain ⟨q, rfl⟩ := exists_tetraSide_eq hi
      exact hp ⟨_, hP.face_mem _ q, (F.place_old D ⟨i, hs⟩ q).symm⟩
    · exact hr ((h.place_mem_iff D).2 ⟨i, hs, hi⟩)

variable (S : P.System φ) {a : Fin S.system.card × Fin 4} {pos : Bool}

/-- **The chain of the tetrahedron is a local cycle** if it continues an oriented system of the
region with the opposite sign at an old triangle. -/
theorem isLocalCycleAt (hP : P.IsRegular) (ha : S.system.mate a = none)
    {i : {i // h.slant.coord i < 0}}
    (haf : ∀ q, S.place (faceMapping S.system a q) = P.face (h.index i) q)
    (hs : S.system.outgoing a = !(h.cell D pos).outgoing ((0 : Fin 1), i.1))
    {y : stdSimplex ℝ (Fin 4)} (hy : h.place D y ∉ (h.block D).rim) :
    IsLocalCycleAt P.around.orientation.toOrientation
      (singularChainPush 3 (h.place D) (h.cell D pos).chain) (h.place D y) := by
  obtain ⟨F⟩ := h.nonempty_filling hP
  let L := D.pushPart F.depth F.depth_nonneg F.depth_lt φ hP F.depth_vertex f
  have hinner : ∀ y : stdSimplex ℝ (Fin 4), h.place D y ∉ (h.block D).rim → ∀ i, 0 < y i :=
    fun y hy i => (y.2.1 i).lt_of_ne' fun hi => hy ((h.place_mem_rim_iff D y).2 ⟨i, hi⟩)
  let g : C(S.Space, P.around.W) := L.onSpace S
  have hg : ∀ z, g z = D.push F.depth (S.place z) := fun _ => rfl
  have hb : ∀ q, h.place D (faceMapping (h.cell D pos) ((0 : Fin 1), i.1) q) =
      D.push F.depth (P.face (h.index i) q) := fun q => F.place_old D i q
  obtain ⟨t, z, hz, hc⟩ := exists_isLocalCycleAt (T := S.system)
    (T' := h.cell D pos) (f := g) (f' := h.place D)
    (o := P.around.orientation.toOrientation) (a := a) (b := ((0 : Fin 1), i.1))
    (fun z z' e => S.isEmbedding.injective (D.injOn_push F.depth F.depth_nonneg F.depth_lt
      (S.place_mem z) (S.place_mem z') e)) (h.injective_place D) ha rfl
    (fun q => (congrArg (D.push F.depth) (haf q)).trans (hb q).symm)
    (by
      rw [hg, haf, ← F.place_old]
      refine hP.inner_subset ⟨h.range_place_subset D (mem_range_self _), fun hr => ?_⟩
      obtain ⟨j, hj, e⟩ := (h.place_mem_iff D).1 hr
      obtain rfl := (faceMiddle_eq_zero_iff _ _).1 e
      exact i.2.not_gt hj)
    (fun t y hy => L.isLocalCycleAt_place S (S.place_cell_notMem hy))
    (fun t y hy ⟨z, hz⟩ => by
      obtain ⟨m, q, e⟩ := F.exists_face_eq D hP.isProper (S.place_mem _) hz.symm
      exact S.place_cell_notMem hy (mem_iUnion.2 ⟨_, q, e⟩))
    (fun t y hy ⟨z, hz⟩ => by
      obtain ⟨j, -, e⟩ := F.exists_eq_zero D hP.isProper (S.place_mem z) hz
      exact (hy j).ne' e)
    hs
  have hΩ : IsOpen (h.place D '' {y | ∀ i, 0 < y i}) := by
    rw [F.image_inner D hP.isProper]
    refine hP.isOpen_inner.sdiff (IsCompact.isClosed ?_)
    rw [← D.range_place]
    exact (isCompact_range D.place.continuous).image_of_continuousOn
      (D.range_place ▸ D.continuousOn_push F.depth)
  refine hc.of_isPreconnected finrank_euclideanSpace_fin hΩ
    (isPreconnected_inner_stdSimplex.image _ (h.place D).continuous.continuousOn)
    (fun w hw => ?_) ?_ (mem_image_of_mem _ hz) (mem_image_of_mem _ (hinner y hy))
  · rw [F.image_inner D hP.isProper] at hw
    exact hP.inner_subset hw.1
  · rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn _ (h.place D)
      (T := (h.place D '' {y | ∀ i, 0 < y i})ᶜ) (fun z hz ⟨z', hz', e⟩ => ?_)
      ((h.cell D pos).boundary_chain_mem ?_)
    · obtain ⟨i, hi⟩ := (h.place_mem_rim_iff D z).1 hz
      exact (hz' i).ne' (h.injective_place D e ▸ hi)
    · have : Finite (h.block D).Index := inferInstanceAs (Finite (Fin 4))
      exact (isClosed_iUnion_of_finite fun i => (isCompact_range
        ((h.block D).face i).continuous).isClosed).preimage (h.place D).continuous

end Region.Fold

end FurtherTheorems.GraphHQFT

end
