/-
The sphere around a point in a wall.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.CircleSphere
import Canon.Lemmas.FurtherTheory.RTDefect.Equator
import Canon.Lemmas.FurtherTheory.RTDefect.HigherData
import Canon.Lemmas.FurtherTheory.RTDefect.SphereTables
import Canon.Lemmas.Supplements.RTDefect.Punctured
import Canon.Lemmas.Supplements.RTDefect.RealisedTables

/-!
# Points in a wall

A circle of wall divides the sphere around a point in a wall into the two regions of the wall.  It
is drawn with one mark in each row, where the circle through the rows crosses the wall.

## Main definitions

* `FurtherTheory.RTDefect.wallDrawing w`: this drawing for the wall `w`.
-/

open CategoryTheory MonoidalCategory TensorCat MonObj Finset DefectTQFT.StratifiedComplex

noncomputable section

universe v u

namespace FurtherTheory.RTDefect

open DefectTQFT DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- The shaded sphere `K` with the wall `w` and its two regions. -/
abbrev withWall (K : StratifiedComplex Shade 1) (w : WallLabel P) :
    StratifiedComplex (HigherLabel P E) 1 :=
  K.mapLabel (shadeMap (D := higherData P E) w w.source w.target)

section Shaded

variable {K : StratifiedComplex Shade 1} {w : WallLabel P} {u : Finset ℕ}

theorem label_withWall_wall (h : K.label u = some wallShade) :
    (withWall E K w).label u = some ⟨2, w⟩ :=
  (congrArg (Option.map _) h).trans rfl

theorem label_withWall_region {b : Bool} (h : K.label u = some (regionShade b)) :
    (withWall E K w).label u = some ⟨3, if b then w.target else w.source⟩ :=
  (congrArg (Option.map _) h).trans rfl

/-- A label of the sphere is the wall or one of its regions. -/
theorem eq_of_label_withWall {y : Σ i, HigherLabel P E i}
    (h : (withWall E K w).label u = some y) :
    y = ⟨2, w⟩ ∨ y = ⟨3, w.source⟩ ∨ y = ⟨3, w.target⟩ := by
  obtain ⟨⟨i, x⟩, -, rfl⟩ := Option.map_eq_some_iff.1 h
  match i, x with
  | 0, x => exact absurd x.2.1 (by decide)
  | 1, x => exact absurd x.2.1 (by decide)
  | 2, _ => exact Or.inl rfl
  | 3, ⟨false, _⟩ => exact Or.inr (Or.inl rfl)
  | 3, ⟨true, _⟩ => exact Or.inr (Or.inr rfl)

/-- There are no lines on the sphere. -/
theorem label_withWall_ne_line (x : LineLabel P E) : (withWall E K w).label u ≠ some ⟨1, x⟩ :=
  fun h => by
    rcases eq_of_label_withWall E h with e | e | e <;>
      exact absurd (congrArg (fun p : Σ i, HigherLabel P E i => (p.1 : ℕ)) e) (by norm_num)

end Shaded

/-- The double cone with the wall `w` and its two regions. -/
def wallSphere (w : WallLabel P) : StratifiedComplex (HigherLabel P E) 1 :=
  withWall E bipyramid w

/-- The double cone triangulates a smooth surface. -/
theorem isRealisable_wallSphere (w : WallLabel P) : Supplements.IsRealisable (wallSphere E w) :=
  (Supplements.isRealisable_of_table hasSigns_bipyramid liesIn_bipyramid 8 6 (2 * ·) le_rfl
    (by decide +kernel)).mapLabel _

theorem label_wallSphere_wall {w : WallLabel P} {u : Finset ℕ} (h : coneShade u = some wallShade) :
    (wallSphere E w).label u = some ⟨2, w⟩ :=
  label_withWall_wall E h

theorem label_wallSphere_region {w : WallLabel P} {u : Finset ℕ} {b : Bool}
    (h : coneShade u = some (regionShade b)) :
    (wallSphere E w).label u = some ⟨3, if b then w.target else w.source⟩ :=
  label_withWall_region E h

open Classical in
/-- The two regions of a wall. -/
abbrev ownRegions (w : WallLabel P) : Finset ι :=
  {w.source, w.target}

open Classical in
/-- The wall among its two regions. -/
abbrev ownWall (w : WallLabel P) : WallAmong P (ownRegions w) :=
  ⟨w, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩

open Classical in
/-- The regions on a shaded sphere with both shades of regions. -/
theorem mem_ownRegions_iff {K : StratifiedComplex Shade 1}
    (h : ∀ b, ∃ s, K.label s = some (regionShade b)) (w : WallLabel P) (i : ι) :
    i ∈ ownRegions w ↔ ∃ s, (withWall E K w).label s = some ⟨3, i⟩ := by
  refine ⟨fun hi => ?_, fun ⟨s, hs⟩ => ?_⟩
  · rcases mem_insert.1 hi with rfl | hi
    · exact (h false).imp fun _ h => label_withWall_region E h
    · obtain rfl := mem_singleton.1 hi
      exact (h true).imp fun _ h => label_withWall_region E h
  · rcases eq_of_label_withWall E hs with e | e | e
    · exact absurd (congrArg (fun p : Σ i, HigherLabel P E i => (p.1 : ℕ)) e) (by norm_num)
    · exact mem_insert.2 (.inl (eq_of_heq (Sigma.mk.inj_iff.1 e).2))
    · exact mem_insert_of_mem (mem_singleton.2 (eq_of_heq (Sigma.mk.inj_iff.1 e).2))

/-- The marks are at `0` and at `2`. -/
theorem mem_wallMarks (v : ℕ) :
    v ∈ {v | ∃ b : Bool, v ∈ [if b then 0 else 2]} ↔ v ∈ ([0, 2] : List ℕ) := by
  rw [Set.mem_ofPred_eq, Bool.exists_bool]
  simp [or_comm]

open Classical in
/-- The sphere of a point in the wall `w`: the equator crosses the wall at `0`, in the upper row,
and at `2`, in the lower row. -/
def wallDrawing (w : WallLabel P) : EquatorialSphere P E where
  sphere := wallSphere E w
  mem_defectSpheres := ⟨_, rfl, isDefectSphere_bipyramid (D := higherData P E) rfl⟩
  regions := ownRegions w
  mem_regions := mem_ownRegions_iff E (K := bipyramid)
    (fun b => ⟨{if b then 6 else 8}, by revert b; decide +kernel⟩) w
  marks b := [if b then 0 else 2]
  nodup_marks := by decide
  mem_marks _ _ h := (label_withWall_ne_line E _ h).elim
  exists_mark u w h := exists_mark_of_piece (exists_piece_of_table _ liesIn_bipyramid mem_wallMarks
    [[0, 2], [2, 0], [0, 4, 2], [2, 4, 0]] (by decide +kernel) h)
  strand _ _ := .inr (ownWall w, 1)
  tangent _ _ := 6
  around b _ := [if b then 2 else 0, 4]
  isPuncture b := fun i : Fin 1 => by
    obtain rfl := Subsingleton.elim i 0
    have key : ∀ b behind : Bool,
        let v := if b then 0 else 2
        let u := if behind then if b then 2 else 0 else 4
        coneShade {v, u} = some wallShade ∧ ({v, u} : Finset ℕ).card = 2 ∧
          (coneSign {v, u} = shuffleSign {u} {v} ↔
            (if behind then (-1 : ℤˣ) else 1) = if b then 1 else -1) := by
      decide +kernel
    have hw (b behind : Bool) := label_wallSphere_wall E (w := w) (key b behind).1
    have hs (b behind : Bool) := (isInward_iff_of_table (shadeMap (D := higherData P E) w w.source
      w.target) hasSigns_bipyramid ⟨congrArg (Option.map Sigma.fst) (key b behind).1,
        (key b behind).2.1⟩).trans (key b behind).2.2
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · exact label_wallSphere_wall E (by cases b <;> decide +kernel)
    · cases b <;> exact List.mem_singleton_self _
    · exact ⟨_, label_wallSphere_region E (b := true) (by cases b <;> decide +kernel)⟩
    · cases b
      · exact isAround_of_table (v := 2) (ε := -1) (l := [6, 0, 4]) _ hasSigns_bipyramid
          liesIn_bipyramid 6 [0, 8, 4] (by decide +kernel)
      · exact isAround_of_table (v := 0) (ε := 1) (l := [6, 2, 4]) _ hasSigns_bipyramid
          liesIn_bipyramid 6 [2, 8, 4] (by decide +kernel)
    · exact .cons ⟨hw b true, hs b true⟩ (.cons ⟨hw b false, hs b false⟩ .nil)
  surface := (isRealisable_wallSphere E w).punctured (marks := fun b => [if b then 0 else 2])
    (by decide) (fun _ _ => StrandLabel.obj (.inr (ownWall w, 1))) fun _ _ => 6
  isPunctured := Supplements.IsRealisable.isPunctured_punctured ..
  left := 8
  right := 6
  left_ne_right := by decide
  label_ends v hv := by
    refine (exists_label_mapLabel _).2 ?_
    revert v
    decide +kernel
  chain_circle := by
    refine (Cycle.chain_coe_cons _ _ _).2 ?_
    have h : List.IsChain (fun u w : ℕ => (bipyramid.label {u, w}).map Sigma.fst = some 3)
        [8, 0, 6, 2, 8] := by decide +kernel
    exact h.imp fun _ _ => (exists_label_mapLabel _).2
  next b _ behind := [if behind then if b then 2 else 0 else 4]
  next_append _ _ := rfl
  isAround b := fun i : Fin 1 => by
    obtain rfl := Subsingleton.elim i 0
    refine ⟨8, ?_, ?_⟩
    · cases b <;> exact List.infix_rfl
    · cases b
      · exact isAround_of_table (v := 2) (ε := -1) (l := [6, 0, 8, 4]) _ hasSigns_bipyramid
          liesIn_bipyramid 6 [0, 8, 4] (by decide +kernel)
      · exact isAround_of_table (v := 0) (ε := 1) (l := [6, 2, 8, 4]) _ hasSigns_bipyramid
          liesIn_bipyramid 6 [2, 8, 4] (by decide +kernel)

/-- The wall consists of two arcs between the marks. -/
theorem hasArcs_wallDrawing (w : WallLabel P) : (wallDrawing E w).HasArcs := fun _ _ =>
  exists_piece_of_table _ liesIn_bipyramid mem_wallMarks
    [[0, 2], [2, 0], [0, 4, 2], [2, 4, 0]] (by decide +kernel)

end FurtherTheory.RTDefect

end
