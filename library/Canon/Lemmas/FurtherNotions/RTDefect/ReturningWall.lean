/-
A wall that comes back to its puncture.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.WallDrawing

/-!
# A wall with one puncture

The sphere around a point in a wall may be drawn with one puncture alone.  Then the equator touches
the wall at this puncture, and the wall leaves it and comes back in one half of the sphere.

## Main definitions

* `FurtherNotions.RTDefect.loopDrawing E w row behind`: this drawing, with the puncture in the row `row`
  and the wall behind the equator or in front of it.
-/

open CategoryTheory Finset DefectTQFT DefectTQFT.RTDefect DefectTQFT.StratifiedComplex
open FurtherTheory.RTDefect

noncomputable section

universe v

namespace FurtherNotions.RTDefect

/-- The double cone over the circle of wall `0, 2, 4` with two vertices `8` and `10` in one of the
regions. -/
abbrev loopCone : StratifiedComplex Shade 1 :=
  bipyramid.starEdge 4 8 10

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- The one puncture. -/
abbrev loopMarks (row r : Bool) : List ℕ :=
  if r = row then [0] else []

/-- The ends of the equator. -/
abbrev loopEnd (row behind right : Bool) : ℕ :=
  if behind ^^ row ^^ right then 10 else 8

/-- The two ends of the wall at the puncture. -/
abbrev loopWalls (row : Bool) : List ℕ :=
  if row then [4, 2] else [2, 4]

theorem isAround_loop (w : WallLabel P) (row behind : Bool) {m : List ℕ}
    (hm : m ∈ [[loopEnd row behind false], []]) :
    IsAround (withWall E loopCone w) 0 (if row then 1 else -1) (loopEnd row behind true ::
      (if behind then loopWalls row else []) ++ m ++ if behind then [] else loopWalls row) := by
  refine isAround_of_table _ (hasSigns_bipyramid.starEdge 4 8 10)
    (liesIn_bipyramid.starEdge 4 8 10) (loopEnd row behind true)
    (if row then if behind then [4, 6, 2, 8] else [10, 4, 6, 2] else if behind then [2, 6, 4, 10]
      else [8, 2, 6, 4]) ?_
  revert m row behind
  decide +kernel

theorem isPuncture_loop (w : WallLabel P) (row behind : Bool) :
    IsPuncture (withWall E loopCone w) {q | q.1 ∈ loopMarks row (decide (q.2 = 1))} 0
      (.inr (ownWall w, -1)) (loopEnd row behind true) (if row then 1 else -1) (loopWalls row) := by
  have key (u : ℕ) (hu : u ∈ [2, 4]) : (withWall E loopCone w).label {0, u} = some ⟨2, w⟩ ∧
      (IsInward (withWall E loopCone w) 0 u ↔ u = 4) := by
    refine ⟨label_withWall_wall E ?_, (isInward_iff_of_table _ (hasSigns_bipyramid.starEdge 4 8 10)
      ?_).trans ?_⟩
    all_goals revert u; decide +kernel
  refine ⟨⟨label_withWall_wall E (by decide +kernel), ?_⟩, (exists_label_mapLabel _).2 ?_, ?_, ?_⟩
  · revert row
    decide
  · revert row behind
    decide +kernel
  · have h := isAround_loop E w row behind (m := []) (by simp)
    cases behind <;> simpa using h
  · obtain ⟨h₂, h₂'⟩ := key 2 (by simp)
    obtain ⟨h₄, h₄'⟩ := key 4 (by simp)
    cases row
    · exact .cons ⟨h₂, by simpa using h₂'⟩ (.cons ⟨h₄, by simpa using h₄'⟩ .nil)
    · exact .cons ⟨h₄, by simpa using h₄'⟩ (.cons ⟨h₂, by simpa using h₂'⟩ .nil)

/-- The wall is the circle `0, 2, 4`. -/
theorem isWallEdge_loop_iff (w : WallLabel P) {u v : ℕ} :
    IsWallEdge (withWall E loopCone w) u v ↔ u ≠ v ∧ u ∈ [0, 2, 4] ∧ v ∈ [0, 2, 4] := by
  have key : ∀ u ∈ ({10, 0, 2, 4, 6, 8} : Finset ℕ), ∀ v ∈ ({10, 0, 2, 4, 6, 8} : Finset ℕ),
      (loopCone.label {u, v}).map Sigma.fst = some 2 ↔ u ∈ [0, 2, 4] ∧ v ∈ [0, 2, 4] := by
    decide +kernel
  refine (isWallEdge_mapLabel _).trans (and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩)
  · obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 h
    have hs := liesIn_bipyramid.starEdge 4 8 10 {u, v} (mem_faces.2 (by rw [hx]; rfl))
    exact (key u (hs (by simp)) v (hs (by simp))).1 h
  · have hs : ∀ u ∈ [0, 2, 4], u ∈ ({10, 0, 2, 4, 6, 8} : Finset ℕ) := by decide
    exact (key u (hs u h.1) v (hs v h.2)).2 h

/-- The wall runs once around. -/
theorem isPiece_loop (w : WallLabel P) (row : Bool) :
    IsPiece (withWall E loopCone w) {v | ∃ b, v ∈ loopMarks row b} [0, 2, 4, 0] := by
  refine ⟨?_, fun u v h => ?_, fun i h => ?_⟩
  · refine .cons_cons ?_ (.cons_cons ?_ (.cons_cons ?_ (.singleton _)))
    all_goals exact (isWallEdge_loop_iff E w).2 (by decide)
  · simp [List.infix_cons_iff, List.prefix_cons_iff] at h
    omega
  · have key : ∀ row : Bool, ∀ i (h : i < 4), (∃ b, [0, 2, 4, 0][i] ∈ loopMarks row b) ↔
      i = 0 ∨ i + 1 = 4 := by decide
    exact key row i h

/-- The sphere triangulates a smooth surface. -/
theorem isRealisable_loop (w : WallLabel P) :
    Supplements.IsRealisable (withWall E loopCone w) :=
  ((Supplements.isRealisable_of_table hasSigns_bipyramid liesIn_bipyramid 8 6 (2 * ·) le_rfl
    (by decide +kernel)).starEdge (by decide) (fun h => absurd (mem_faces.1 h) (by decide +kernel))
      (mem_faces.2 (by decide +kernel))).mapLabel _

open Classical in
/-- The sphere of a point in the wall `w`, with one mark in the row `row` and the wall in one half
of the sphere. -/
def loopDrawing (w : WallLabel P) (row behind : Bool) : EquatorialSphere P E where
  sphere := withWall E loopCone w
  mem_defectSpheres := ⟨wallSphere E w, (class_mk_eq_mk_iff.2
    ((equivalent_starEdge (P := bipyramid) (by decide +kernel)).mapLabel _)),
    isDefectSphere_bipyramid (D := higherData P E) rfl⟩
  regions := ownRegions w
  mem_regions := mem_ownRegions_iff E (K := loopCone)
    (fun b => ⟨{if b then 6 else 8}, by revert b; decide +kernel⟩) w
  marks := loopMarks row
  nodup_marks := by cases row <;> decide
  mem_marks _ _ h := (label_withWall_ne_line E _ h).elim
  exists_mark u v h := by
    refine ⟨0, row, by simp, ?_⟩
    obtain rfl | hu := eq_or_ne u 0
    · exact .refl
    · exact .single ((isWallEdge_loop_iff E w).2 ⟨hu, ((isWallEdge_loop_iff E w).1 h).2.1, by simp⟩)
  strand _ _ := .inr (ownWall w, -1)
  tangent _ _ := loopEnd row behind true
  around _ _ := loopWalls row
  isPuncture r i := by
    cases r <;> cases row
    · obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      exact isPuncture_loop E w false behind
    · exact i.elim0
    · exact i.elim0
    · obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      exact isPuncture_loop E w true behind
  surface := (isRealisable_loop E w).punctured (marks := loopMarks row) (by cases row <;> decide)
    (fun _ _ => StrandLabel.obj (.inr (ownWall w, -1))) fun _ _ => loopEnd row behind true
  isPunctured := Supplements.IsRealisable.isPunctured_punctured ..
  left := loopEnd row behind false
  right := loopEnd row behind true
  left_ne_right := by revert row behind; decide
  label_ends v hv := by
    refine (exists_label_mapLabel _).2 ?_
    revert v row behind
    decide +kernel
  chain_circle := by
    refine (Cycle.chain_coe_cons _ _ _).2 ?_
    have h : ∀ row behind : Bool, List.IsChain
        (fun u w : ℕ => (loopCone.label {u, w}).map Sigma.fst = some 3)
        (loopEnd row behind false :: (loopMarks row true ++ loopEnd row behind true ::
          (loopMarks row false).reverse ++ [loopEnd row behind false])) := by decide +kernel
    exact (h row behind).imp fun _ _ => (exists_label_mapLabel _).2
  next _ _ b := if b = behind then loopWalls row else []
  next_append _ _ := by cases behind <;> simp
  isAround r i := by
    have h := isAround_loop E w row behind (m := [loopEnd row behind false]) (by simp)
    cases r <;> cases row
    · obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      refine ⟨_, List.infix_rfl, ?_⟩
      cases behind <;> exact h
    · exact i.elim0
    · exact i.elim0
    · obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      refine ⟨_, List.infix_rfl, ?_⟩
      cases behind <;> exact h

end FurtherNotions.RTDefect

end
