/-
The fused knot with its rings drawn over a grid diagram.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.PackedPolygons
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Rings.GridClass
import Canon.Lemmas.FurtherProofs.HaydenSundberg.RingedKnot

/-!
# A grid diagram of the fused knot and its rings

A checked run of triangle moves turns the rings into rectangles over the grid of the fused knot and
spaces the columns and the rows evenly.

## Main definitions

* `FurtherProofs.HaydenSundberg.ringedGrid`: the grid diagram.

## Main results

* `FurtherProofs.HaydenSundberg.exists_isotopicB_ringedGrid`: the smooth fused knot with its rings
  is isotopic to the link of the grid diagram.
-/

open Canon Knot Knot.PolygonChain
open scoped Manifold

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- The grid diagram of the fused knot and its rings. -/
def ringedGrid : GridDiagram 25 where
  X := ⟨![17, 21, 14, 13, 12, 1, 9, 8, 7, 6, 5, 4, 3, 16, 11, 2, 15, 10, 19, 24, 18, 22, 0, 20, 23],
    ![22, 5, 15, 12, 11, 10, 9, 8, 7, 6, 17, 14, 4, 3, 2, 16, 13, 0, 20, 18, 23, 1, 21, 24, 19],
    by decide, by decide⟩
  O := ⟨![24, 0, 4, 9, 18, 11, 13, 5, 3, 2, 8, 14, 6, 10, 7, 12, 22, 16, 23, 20, 21, 17, 19, 1, 15],
    ![1, 23, 9, 8, 2, 7, 12, 14, 10, 3, 13, 5, 15, 6, 11, 24, 17, 21, 4, 22, 19, 20, 16, 18, 0],
    by decide, by decide⟩
  O_ne_X := by decide
  pos := by omega

/-- The square inscribed in a ring. -/
def ringPolygon (i : Fin 4) : List Point :=
  let c := ringCentre i
  let r := ringRadius i
  [(c.1 + r, c.2.1, c.2.2), (c.1, c.2.1 + r, c.2.2), (c.1 - r, c.2.1, c.2.2),
    (c.1, c.2.1 - r, c.2.2)]

/-- The fused knot and the squares. -/
def ringedPolygons : List (List Point) := fusedPolygon :: List.ofFn ringPolygon

/-- A column of each component of the grid diagram, the knot first. -/
def ringedColumn : Fin 5 → Fin 25 := ![20, 2, 7, 13, 3]

/-- The numbers of columns of the components. -/
def ringedSize : Fin 5 → ℕ := ![17, 2, 2, 2, 2]

/-- The polygons over the grid. -/
def ringedGridPolygons : List (List Point) :=
  List.ofFn fun i => gridPolygon ringedGrid (ringedColumn i) 1 (ringedSize i)

/-- The moves from the fused knot and the squares to the polygons over the grid. -/
def ringedGridSteps : List Step :=
  [.insert 3 1 (13, 16, 1), .insert 3 2 (13, 10, 1), .delete 3 5, .insert 0 44 (14, 11, -1),
    .delete 0 68, .insert 0 4 (14, 7, -1), .delete 0 68, .insert 2 3 (10, 5, 1),
    .insert 2 2 (10, 8, 1), .delete 2 5, .insert 1 3 (11, 4, 1), .insert 1 2 (11, 14, 1),
    .delete 1 5, .insert 0 17 (15, 12, -1), .delete 0 68, .insert 4 3 (6, 9, 1),
    .insert 4 2 (6, 13, 1), .delete 4 5, .insert 0 28 (16, 22, 1), .delete 0 68,
    .insert 0 67 (16, 15, -1), .delete 0 68, .insert 0 36 (12, 6, -1), .delete 0 68,
    .insert 0 3 (9, 6, 1), .delete 0 68, .insert 3 1 (13, 10, -1), .insert 3 2 (17, 10, -1),
    .delete 3 6, .insert 0 66 (12, 6, 1), .delete 0 68, .insert 3 2 (17, 16, -1),
    .insert 3 2 (13, 16, -1), .delete 3 7, .insert 0 64 (8, 7, 1), .delete 0 68,
    .insert 0 0 (8, 7, -1), .delete 0 68, .insert 0 64 (5, 11, -1), .delete 0 68,
    .insert 0 0 (5, 11, 1), .delete 0 68, .insert 4 3 (3, 9, -1), .insert 4 2 (6, 9, -1),
    .delete 4 6, .insert 0 24 (4, 12, 1), .delete 0 68, .insert 0 0 (4, 12, -1), .delete 0 68,
    .insert 4 4 (3, 13, 1), .insert 4 2 (3, 9, 1), .delete 4 7, .insert 0 18 (18, 19, 1),
    .delete 0 68, .insert 0 2 (18, 23, 1), .delete 0 68, .insert 0 21 (19, 20, 1), .delete 0 68,
    .insert 0 0 (19, 24, 1), .delete 0 68, .insert 0 38 (20, 21, 1), .delete 0 68,
    .insert 0 0 (20, 18, 1), .delete 0 68, .insert 0 25 (21, 22, 1), .delete 0 68,
    .insert 0 3 (21, 17, -1), .delete 0 68, .insert 0 0 (21, 17, 1), .delete 0 68,
    .insert 2 2 (7, 8, 1), .delete 2 1, .insert 2 0 (7, 5, 1), .insert 1 2 (2, 14, 1),
    .insert 1 2 (2, 4, 1), .delete 1 6, .insert 1 1 (2, 4, -1), .insert 1 2 (11, 4, -1),
    .delete 1 7, .insert 0 27 (12, 3, -1), .delete 0 68, .insert 0 2 (12, 3, 1), .delete 0 68,
    .insert 0 67 (8, 3, -1), .delete 0 68, .insert 0 10 (15, 2, -1), .delete 0 68,
    .insert 0 0 (9, 2, -1), .delete 0 68, .insert 0 15 (1, 21, 1), .delete 0 68,
    .insert 0 36 (5, 1, -1), .delete 0 68, .insert 0 57 (0, 17, -1), .delete 0 68,
    .insert 0 12 (23, 1, -1), .delete 0 68, .insert 0 60 (0, 24, 1), .delete 0 68,
    .insert 0 47 (22, 0, -1), .delete 0 68, .insert 0 2 (22, 0, 1), .delete 0 68,
    .insert 0 67 (1, 0, -1), .delete 0 68, .insert 0 40 (14, 7, 1), .delete 0 68,
    .insert 0 0 (14, 11, 1), .delete 0 68, .insert 0 18 (15, 12, 1), .delete 0 68,
    .insert 2 4 (10, 8, -1), .delete 2 1, .insert 2 0 (7, 8, -1), .insert 0 28 (16, 15, 1),
    .delete 0 68, .insert 0 36 (9, 6, -1), .delete 0 68, .insert 4 5 (6, 13, -1),
    .insert 4 2 (3, 13, -1), .delete 4 8, .insert 0 12 (4, 18, -1), .delete 0 68,
    .insert 3 5 (17, 10, 1), .insert 3 2 (17, 16, 1), .delete 3 8, .insert 0 2 (20, 18, -1),
    .delete 0 68, .insert 0 4 (20, 21, -1), .delete 0 68, .insert 0 22 (21, 22, -1), .delete 0 68,
    .insert 0 55 (22, 19, 1), .delete 0 68, .insert 0 2 (22, 19, -1), .delete 0 68,
    .insert 0 27 (23, 20, 1), .delete 0 68, .insert 0 49 (24, 23, 1), .delete 0 68,
    .insert 0 3 (24, 15, -1), .delete 0 68, .insert 0 0 (24, 15, 1), .delete 0 68,
    .insert 0 67 (24, 23, -1), .delete 0 68, .insert 2 4 (10, 5, -1), .delete 2 7,
    .insert 2 0 (7, 5, -1), .insert 0 35 (8, 3, 1), .delete 0 68, .insert 0 9 (9, 2, 1),
    .delete 0 68, .insert 0 4 (15, 2, 1), .delete 0 68, .insert 0 12 (1, 21, -1), .delete 0 68,
    .insert 0 28 (0, 24, -1), .delete 0 68, .insert 0 67 (0, 17, 1), .delete 0 68,
    .insert 0 10 (23, 1, 1), .delete 0 68, .insert 0 4 (5, 1, 1), .delete 0 68,
    .insert 0 34 (1, 0, 1), .delete 0 68, .insert 1 3 (11, 14, -1), .insert 1 2 (2, 14, -1),
    .delete 1 8, .insert 0 18 (16, 22, -1), .delete 0 68, .insert 0 44 (4, 18, 1), .delete 0 68,
    .insert 0 15 (18, 19, -1), .delete 0 68, .insert 0 4 (18, 23, -1), .delete 0 68,
    .insert 0 21 (19, 20, -1), .delete 0 68, .insert 0 66 (19, 24, -1), .delete 0 68,
    .insert 0 5 (23, 20, -1), .delete 0 68]

/-- The fused knot and the squares are embedded. -/
theorem isValid_ringedPolygons : IsValid ringedPolygons :=
  PackedPolygons.isValid_of_validB 100 (by decide +kernel)

/-- The polygons over the grid are embedded. -/
theorem isValid_ringedGridPolygons : IsValid ringedGridPolygons :=
  PackedPolygons.isValid_of_validB 100 (by decide +kernel)

/-- The moves end at the polygons over the grid. -/
theorem ringedGridSteps_run : run ringedGridSteps ringedPolygons = some (List.ofFn fun i : Fin 5 =>
    (ringedGridPolygons.getD i []).rotate (![35, 7, 2, 5, 7] i)) :=
  PackedPolygons.eq_some_of_runsB 100 (by decide +kernel)

/-- The columns of the grid diagram belong to the five components. -/
theorem exists_componentPerm_pow_ringedColumn (a : Fin 25) : ∃ (i : Fin 5) (m : Fin 17),
    (ringedGrid.componentPerm ^ (m : ℕ)) (ringedColumn i) = a := by
  decide +kernel +revert

/-- The polygons of the fused knot and of the squares. -/
theorem polyLink_ringedPolygons : polyLink 5 1 ringedPolygons =
    Fin.cons (fusedPolygon.map (point 1)) fun i =>
      ringSquare ![(ringCentre i).1, (ringCentre i).2.1, (ringCentre i).2.2]
        ![ringRadius i, ringRadius i, 1] := by
  refine funext (Fin.cases rfl fun i => ?_)
  rw [polyLink, ringedPolygons, Fin.val_succ, List.getD_cons_succ,
    List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp [ringPolygon, ringSquare, flatSite, point, sub_eq_add_neg]

/-- **The grid diagram of the fused knot and its rings.**  The smooth fused knot with its rings is
isotopic to the link of the grid diagram. -/
theorem exists_isotopicB_ringedGrid : ∃ e : Fin 5 ≃ Fin ringedGrid.link.numComponents,
    (ringLink isTwistSites_ringSite disjoint_ringedKnot).IsotopicB
      (Link.ofPeriodOne ringedGrid.link e) := by
  have h1 : IsRoundedBy (polyLink 5 1 ringedGridPolygons)
      (ringLink isTwistSites_ringSite disjoint_ringedKnot) := by
    refine ((spec_of_run (n := 5) one_pos rfl (isValid_ringedPolygons.embedded one_pos rfl)
      ringedGridSteps_run).2.2 _ (polyLink_ringedPolygons ▸ isRoundedBy_ringedKnot)).of_isRotated
        fun i => ?_
    rw [polyLink, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    exact (List.IsRotated.forall _ _).map _
  have h2 := isValid_ringedGridPolygons.embedded (n := 5) one_pos rfl
  have h3 : (1 : ℝ) = ((1 : ℕ) : ℝ)⁻¹ := by simp
  obtain ⟨e, he⟩ := exists_isRoundedWithin_link ringedGrid (b := ringedColumn) (N := ringedSize)
    (by decide +kernel) (fun a => by
      obtain ⟨i, m, h⟩ := exists_componentPerm_pow_ringedColumn a
      exact ⟨i, m, h⟩) one_pos (h3 ▸ h2)
  exact ⟨e, h1.isotopic (h3 ▸ he.isRoundedBy) h2⟩

end FurtherProofs.HaydenSundberg

end
