/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.OneCell
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Filling
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Union

/-!
# The tetrahedron beneath the triangles as a region

The tetrahedron in the collar of a region is a region with four triangles.  The region pushed into
itself and the tetrahedron are glued to the region with the other triangles.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Fold.block`: the tetrahedron as a region.
* `FurtherTheorems.GraphHQFT.Region.Fold.Filling.gluing`: the gluing.
* `FurtherTheorems.GraphHQFT.Region.Fold.system`: the system of one tetrahedron.
-/

open Function Set DefectTQFT HQFT DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem FieldTheoryResults.RimSystem
  AlgebraicTopology Manifold
open FieldTheoryResults.Orbifold (freeFaces faceMapping)
open scoped Manifold unitInterval

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region.Fold

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {ι : Type}
  {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)} (h : P.Fold f) (D : P.Model)

/-- **The tetrahedron as a region** with its four sides. -/
abbrev block : Region X x :=
  { P with
    carrier := range (h.place D)
    Index := Fin 4
    face := fun i => (h.place D).comp (tetraSide i) }

theorem place_mem_rim_iff (y : stdSimplex ℝ (Fin 4)) :
    h.place D y ∈ (h.block D).rim ↔ ∃ j, y j = 0 := by
  constructor
  · intro hy
    obtain ⟨i, q, hq⟩ := mem_iUnion.1 hy
    exact ⟨i, h.injective_place D hq ▸ tetraSide_apply_self i q⟩
  · rintro ⟨i, hi⟩
    obtain ⟨q, rfl⟩ := exists_tetraSide_eq hi
    exact mem_iUnion.2 ⟨i, q, rfl⟩

theorem isProper_block : (h.block D).IsProper where
  rim_subset := iUnion_subset fun i => by
    rintro - ⟨q, rfl⟩
    exact mem_range_self _
  injective_face i i' e := by
    have e₁ : tetraSide i stdSimplex.barycenter = tetraSide i' stdSimplex.barycenter :=
      h.injective_place D (DFunLike.congr_fun e _)
    exact (faceMiddle_eq_zero_iff _ _).1
      ((congrArg (· i) e₁).symm.trans (tetraSide_apply_self _ _))

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The tetrahedron is a part of the region with the other triangles. -/
def blockPart : (h.block D).Part (P.withTriangles f) φ :=
  .ofMap (.id _) injective_id (h.range_place_subset D)
    (fun q _ c hc => (singularChainPush_id (X := P.around.W) 3 c).symm ▸ hc) (fun _ _ hq => hq)
    (fun _ => 1) (fun _ _ => rfl) fun p p' _ hp => by
      rw [inv_one, one_mul, mul_one]
      exact PathDegree.deg_eq_of_apply_eq _ _ _ fun t => Subtype.ext (hp t)

variable {h} in
/-- **The region pushed into itself and the tetrahedron** make the region with the other
triangles. -/
def Filling.gluing (F : h.Filling) (hP : P.IsRegular) :
    Gluing P (h.block D) (P.withTriangles f) φ where
  left := D.pushPart F.depth F.depth_nonneg F.depth_lt φ hP F.depth_vertex f
  right := h.blockPart D φ
  carrier_subset := (F.carrier_subset D).trans (union_subset_union_right _ (image_id _).ge)
  Common := {i // h.slant.coord i < 0}
  first := h.index
  second := Subtype.val
  injective_first := h.index_injective
  injective_second := Subtype.val_injective
  face_eq i q := (F.place_old D i q).symm
  exists_of_eq q hq := by
    rintro - ⟨y, rfl⟩ e
    exact F.exists_face_eq D hP.isProper hq e
  exists_left i hi := by
    obtain ⟨j, hj⟩ := h.exists_old i hi
    refine ⟨j, fun q => (DFunLike.congr_fun hj q).trans ?_⟩
    exact (D.push_eq_self F.depth (F.depth_old i hi q)).symm
  exists_right i hi := by
    have hi' : 0 < h.slant.coord i := (h.slant.coord_ne i).lt_or_gt.resolve_left fun h' =>
      hi ⟨⟨i, h'⟩, rfl⟩
    obtain ⟨j, hj⟩ := h.exists_new i hi'
    exact ⟨j, fun q => (DFunLike.congr_fun hj q).trans (h.place_new D hi' q).symm⟩
  face_cases j := by
    rcases h.face_cases j with ⟨i, hi, hj⟩ | ⟨i, hi, hj⟩
    · exact .inl ⟨i, hi, fun q => (DFunLike.congr_fun hj q).trans
        (D.push_eq_self F.depth (F.depth_old i hi q)).symm⟩
    · refine .inr ⟨i, ?_, fun q => (DFunLike.congr_fun hj q).trans (h.place_new D hi q).symm⟩
      rintro ⟨m, rfl⟩
      exact m.2.not_gt hi

variable {h} in
instance (F : h.Filling) (hP : P.IsRegular) : Fintype (F.gluing D φ hP).Common :=
  inferInstanceAs (Fintype {i // h.slant.coord i < 0})

variable {φ} (T : (P.withTriangles f).System φ)

/-- The tetrahedron in the space of a system. -/
def lift : C(stdSimplex ℝ (Fin 4), T.Space) :=
  ⟨fun y => T.isEmbedding.toHomeomorph.symm
      ⟨h.place D y, T.range_place.ge (h.range_place_subset D (mem_range_self y))⟩,
    T.isEmbedding.toHomeomorph.symm.continuous.comp ((h.place D).continuous.subtype_mk _)⟩

theorem place_lift (y : stdSimplex ℝ (Fin 4)) : T.place (h.lift D T y) = h.place D y :=
  congrArg Subtype.val (T.isEmbedding.toHomeomorph.apply_symm_apply _)

/-- The system of the tetrahedron. -/
def cell (pos : Bool) : TetraSystem (stdSimplex ℝ (Fin 4)) (h.place D ⁻¹' (h.block D).rim) :=
  oneCell (.refl _) (h.place_mem_rim_iff D) pos

/-- **The system of the tetrahedron in the region**, with the degrees of a system of the region. -/
def system (hT : ∀ z, T.gauge z = 1) (pos : Bool) (hs : ∀ y, h.place D y ∉ (h.block D).rim →
      IsLocalCycleAt P.around.orientation.toOrientation
        (singularChainPush 3 (h.place D) (h.cell D pos).chain) (h.place D y)) :
    (h.block D).System φ where
  Space := stdSimplex ℝ (Fin 4)
  place := h.place D
  isEmbedding :=
    ((h.place D).continuous.isClosedEmbedding (h.injective_place D)).isEmbedding
  range_place := rfl
  system := h.cell D pos
  isGlued := isGlued_oneCell _ _ pos
  isLocalCycleAt := hs
  mem_freeFaces g := by
    refine (Set.ext_iff.1 (freeFaces_oneCell _ (h.place_mem_rim_iff D) pos) g).trans ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, fun q => rfl⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, funext fun q => (h.injective_place D (hi q)).symm⟩
  degree := T.degree.comap (h.lift D T)
  gauge _ := 1
  gauge_vertex _ _ _ _ := rfl
  degree_free p := by
    have hj : ∀ q : (h.block D).free (h.place D),
        h.lift D T q.1 ∈ (P.withTriangles f).free T.place := fun q => by
      show T.place _ ∉ P.graph
      rw [h.place_lift]
      exact q.2
    let j : C((h.block D).free (h.place D), (P.withTriangles f).free T.place) :=
      ⟨fun q => ⟨h.lift D T q.1, hj q⟩,
        ((h.lift D T).continuous.comp continuous_subtype_val).subtype_mk hj⟩
    refine (T.degree_free (p.map j.continuous)).trans ?_
    rw [hT, hT]
    refine congrArg (1⁻¹ * · * 1) (PathDegree.deg_eq_of_apply_eq _ _ _ fun t => Subtype.ext ?_)
    exact h.place_lift D T _

end FurtherTheorems.GraphHQFT.Region.Fold

end
