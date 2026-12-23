/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.SeamPoints
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Sides
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Union

/-!
# The seam of a gluing of regions

The edges, faces and vertices that two systems in the parts of a region have in common are those of
the common triangles.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Gluing.seam`: the common triangles in the space of a system.

## Main results

* `mem_edgeCentres_inter`, `mem_faceCentres_inter`, `mem_vertexPoints_inter`: the common middles of
  edges, the common barycentres of faces and the common vertices.
-/

open Function Set HQFT DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem FieldTheoryResults.RimSystem
  FieldTheoryResults.DeltaSurface
open FieldTheoryResults.Orbifold (faceMapping cellCentre)
open scoped Classical

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region.Gluing

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G] {P₀ P₁ P : Region X x}
  {φ : FundamentalGroup.Concat X x ≃* G} (g : Gluing P₀ P₁ P φ) (S₀ : P₀.System φ)
  (S₁ : P₁.System φ) (T : P.System φ) (h₀ : P₀.IsProper) (h₁ : P₁.IsProper) (hP : P.IsRegular)

include h₀ in
theorem map_face_mem (c : g.Common) (q : stdSimplex ℝ (Fin 3)) :
    g.left.map (P₀.face (g.first c) q) ∈ range T.place :=
  T.range_place ▸ g.left.mapsTo (h₀.face_mem _ q)

/-- **The common triangles** in the space of a system. -/
def seam (c : g.Common) : C(stdSimplex ℝ (Fin 3), T.Space) :=
  ⟨fun q => T.isEmbedding.toHomeomorph.symm ⟨_, g.map_face_mem T h₀ c q⟩,
    T.isEmbedding.toHomeomorph.symm.continuous.comp ((g.left.continuousOn.comp_continuous
      (P₀.face _).continuous (h₀.face_mem _)).subtype_mk _)⟩

theorem place_seam (c : g.Common) (q : stdSimplex ℝ (Fin 3)) :
    T.place (g.seam T h₀ c q) = g.left.map (P₀.face (g.first c) q) :=
  congrArg Subtype.val (T.isEmbedding.toHomeomorph.apply_symm_apply _)

theorem seam_eq_seam_iff {c c' : g.Common} {q q' : stdSimplex ℝ (Fin 3)} :
    g.seam T h₀ c q = g.seam T h₀ c' q' ↔ P₀.face (g.first c) q = P₀.face (g.first c') q' := by
  rw [← T.isEmbedding.injective.eq_iff, place_seam, place_seam,
    g.left.injOn.eq_iff (h₀.face_mem _ q) (h₀.face_mem _ q')]

theorem left_lift_eq_seam_iff {z : S₀.Space} {c : g.Common} {q : stdSimplex ℝ (Fin 3)} :
    g.left.lift S₀ T z = g.seam T h₀ c q ↔ S₀.place z = P₀.face (g.first c) q := by
  rw [← T.isEmbedding.injective.eq_iff, place_seam, g.left.place_lift,
    g.left.injOn.eq_iff (S₀.place_mem z) (h₀.face_mem _ q)]

include h₁ in
theorem right_lift_eq_seam_iff {z : S₁.Space} {c : g.Common} {q : stdSimplex ℝ (Fin 3)} :
    g.right.lift S₁ T z = g.seam T h₀ c q ↔ S₁.place z = P₁.face (g.second c) q := by
  rw [← T.isEmbedding.injective.eq_iff, place_seam, g.right.place_lift, g.face_eq,
    g.right.injOn.eq_iff (S₁.place_mem z) (h₁.face_mem _ q)]

include h₁ hP in
/-- The centre of a cell of the first system that lies in the other is one of a common triangle. -/
theorem exists_seam_cellCentre {t : Fin S₀.system.card} {K : Finset (Fin 4)} (hK : K.Nonempty)
    (hr : g.left.lift S₀ T (S₀.system.cell t (cellCentre K)) ∈ range (g.right.lift S₁ T)) :
    ∃ c S, S.card = K.card ∧
      g.seam T h₀ c (cellCentre S) = g.left.lift S₀ T (S₀.system.cell t (cellCentre K)) := by
  obtain ⟨a, b, w, hab, hw⟩ := (g.isSeam S₀ S₁ T h₀ h₁ hP).reaches t _ hr
  obtain ⟨c, hc, -⟩ := g.exists_of_isMatched S₀ S₁ T h₀ h₁ hab
  obtain ⟨L, hL, e⟩ := (exists_cellCentre_of_eqvGen hw hK.card_pos).1 ⟨K, rfl, rfl⟩
  obtain ⟨S, hS, rfl⟩ :=
    exists_of_map_succAbove_eq_cellCentre (Finset.card_pos.1 (hK.card_pos.trans_eq hL.symm)) e
  exact ⟨c, S, hS.trans hL, ((g.left_lift_eq_seam_iff S₀ T h₀).2
    ((congrArg S₀.place (eq_of_eqvGen_cell hw)).trans (hc _))).symm⟩

include h₁ in
/-- The faces of the two systems on a common triangle. -/
theorem exists_faces (c : g.Common) :
    ∃ a b, (∀ q, g.left.lift S₀ T (faceMapping S₀.system a q) = g.seam T h₀ c q) ∧
      ∀ q, g.right.lift S₁ T (faceMapping S₁.system b q) = g.seam T h₀ c q := by
  obtain ⟨a, -, ha⟩ := S₀.exists_faceMapping_eq h₀ (g.first c)
  obtain ⟨b, -, hb⟩ := S₁.exists_faceMapping_eq h₁ (g.second c)
  exact ⟨a, b, fun q => (g.left_lift_eq_seam_iff S₀ T h₀).2 (ha q),
    fun q => (g.right_lift_eq_seam_iff S₁ T h₀ h₁).2 (hb q)⟩

include h₁ hP

/-- **The common middles of edges** are those of the sides of the common triangles. -/
theorem mem_edgeCentres_inter (z : T.Space) :
    z ∈ S₀.system.edgeCentres.image (g.left.lift S₀ T) ∩
        S₁.system.edgeCentres.image (g.right.lift S₁ T) ↔
      ∃ p : g.Common × Fin 3, g.seam T h₀ p.1 (sideMiddlePoint p.2) = z := by
  rw [Finset.mem_inter]
  constructor
  · rintro ⟨hz, hz'⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨t, u, v, huv, rfl⟩ := S₀.system.mem_edgeCentres.1 hx
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hz'
    rw [edgeCentre, edgeMiddle_eq_cellCentre huv.ne] at hy ⊢
    obtain ⟨c, S, hS, e⟩ := g.exists_seam_cellCentre S₀ S₁ T h₀ h₁ hP
      (Finset.insert_nonempty u {v}) ⟨y, hy⟩
    rw [Finset.card_pair huv.ne, Finset.card_eq_two] at hS
    obtain ⟨p, q, hpq, rfl⟩ := hS
    obtain ⟨m, hm⟩ : ∃ m : Fin 3, sideMiddlePoint m = cellCentre {p, q} := by
      rcases hpq.lt_or_gt with hlt | hlt
      · rw [← edgeMiddle_eq_cellCentre hpq]
        exact exists_sideMiddlePoint_eq hlt
      · rw [Finset.pair_comm, ← edgeMiddle_eq_cellCentre hpq.symm]
        exact exists_sideMiddlePoint_eq hlt
    exact ⟨(c, m), (congrArg (g.seam T h₀ c) hm).trans e⟩
  · rintro ⟨⟨c, m⟩, rfl⟩
    obtain ⟨a, b, ha, hb⟩ := g.exists_faces S₀ S₁ T h₀ h₁ c
    exact ⟨Finset.mem_image.2 ⟨_, faceMapping_side_mem S₀.system a m, ha _⟩,
      Finset.mem_image.2 ⟨_, faceMapping_side_mem S₁.system b m, hb _⟩⟩

/-- **The common barycentres of faces** are those of the common triangles. -/
theorem mem_faceCentres_inter (z : T.Space) :
    z ∈ S₀.system.faceCentres.image (g.left.lift S₀ T) ∩
        S₁.system.faceCentres.image (g.right.lift S₁ T) ↔
      ∃ c, g.seam T h₀ c stdSimplex.barycenter = z := by
  rw [Finset.mem_inter]
  constructor
  · rintro ⟨hz, hz'⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨t, j, rfl⟩ := S₀.system.mem_faceCentres.1 hx
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hz'
    have hj : faceMiddle j = cellCentre (Finset.univ.map (Fin.succAboveEmb j)) := by
      rw [← FieldTheoryResults.Orbifold.map_cellCentre _ Finset.univ_nonempty, ← barycenter_eq_cellCentre]
      rfl
    rw [faceCentre, hj] at hy ⊢
    obtain ⟨c, S, hS, e⟩ := g.exists_seam_cellCentre S₀ S₁ T h₀ h₁ hP
      Finset.univ_nonempty.map ⟨y, hy⟩
    rw [Finset.card_map, Finset.card_univ, Finset.card_eq_iff_eq_univ] at hS
    rw [hS, ← barycenter_eq_cellCentre] at e
    exact ⟨c, e⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨a, b, ha, hb⟩ := g.exists_faces S₀ S₁ T h₀ h₁ c
    exact ⟨Finset.mem_image.2 ⟨_, S₀.system.mem_faceCentres.2 ⟨a.1, a.2, rfl⟩, ha _⟩,
      Finset.mem_image.2 ⟨_, S₁.system.mem_faceCentres.2 ⟨b.1, b.2, rfl⟩, hb _⟩⟩

/-- **The common vertices** are those of the common triangles. -/
theorem mem_vertexPoints_inter (z : T.Space) :
    z ∈ S₀.system.vertexPoints.image (g.left.lift S₀ T) ∩
        S₁.system.vertexPoints.image (g.right.lift S₁ T) ↔
      ∃ p : g.Common × Fin 3, g.seam T h₀ p.1 (stdSimplex.vertex p.2) = z := by
  rw [Finset.mem_inter]
  constructor
  · rintro ⟨hz, hz'⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨t, i, rfl⟩ := S₀.system.mem_vertexPoints.1 hx
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hz'
    rw [← FieldTheoryResults.Orbifold.cellCentre_singleton] at hy ⊢
    obtain ⟨c, S, hS, e⟩ := g.exists_seam_cellCentre S₀ S₁ T h₀ h₁ hP
      (Finset.singleton_nonempty i) ⟨y, hy⟩
    rw [Finset.card_singleton, Finset.card_eq_one] at hS
    obtain ⟨l, rfl⟩ := hS
    exact ⟨(c, l), by rw [← FieldTheoryResults.Orbifold.cellCentre_singleton, e]⟩
  · rintro ⟨⟨c, l⟩, rfl⟩
    obtain ⟨a, b, ha, hb⟩ := g.exists_faces S₀ S₁ T h₀ h₁ c
    refine ⟨Finset.mem_image.2 ⟨_, S₀.system.mem_vertexPoints.2 ⟨a.1, a.2.succAbove l, ?_⟩, ha _⟩,
      Finset.mem_image.2 ⟨_, S₁.system.mem_vertexPoints.2 ⟨b.1, b.2.succAbove l, ?_⟩, hb _⟩⟩
    all_goals
      show _ = TetraSystem.cell _ _ _
      rw [stdSimplex.map_vertex]

end FurtherTheorems.GraphHQFT.Region.Gluing

end
