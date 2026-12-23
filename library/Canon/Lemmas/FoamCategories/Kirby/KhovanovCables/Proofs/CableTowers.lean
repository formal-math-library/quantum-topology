/-
The words and the shifts of the towers of cables.
-/
import Canon.Lemmas.FoamCategories.Kirby.CabledLayerMoves
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CableReading
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TowerWord
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SatelliteFamily

/-!
# The towers of cables as words

The stages of the tower of a cable make up the word of the cable.  In the normalisation that takes
the writhe off the quantum degrees both shifts of the tower are those of the negative crossings, and
the shifts of the colours come to the quantum degrees.

## Main results

* `FoamCat.fits_cableWord`: the word of a cable.
* `FoamCat.TangleMarking.shifts_addShifts`: the shifts of towers of cabled layers.
* `FoamCat.TangleMarking.stagesWord_colourTower`, `FoamCat.TangleMarking.stageOffset_colourTower`:
  the stages in the word.
-/

open Diagram.Layered

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- The word of a cable, layer by layer. -/
theorem cableWord_segmentBase (ls : List (TangleLayer r)) (m : Fin r → ℕ) :
    cableWord ls (segmentBase ls m) = cabledWord (cableBase m) ls := by
  have h : ∀ ls : List (TangleLayer r), cabledWord (cableBase m) ls = (ls.map fun l =>
      (cabledPiece (cableBase m) l.2.1).map
        (PlanarPiece.move (cabledWidth (cableBase m) l.1))).flatten := by
    intro ls
    induction ls with
    | nil => rfl
    | cons l ls ih => rw [cabledWord, ih]; rfl
  rw [cableWord, List.map_flatten, h]
  refine congrArg List.flatten (List.ext_getElem (by simp) fun j hj hj' => ?_)
  have hl : j < ls.length := by simpa using hj'
  simp only [List.getElem_map, List.getElem_zipWith, List.getElem_range, cabledLayer]
  refine map_ofLayer_cableLayer (cableBase m) _ _ 0 fun s σ hσ => ?_
  have h1 := congrArg (·[s]?) ((map_strand_layerSegments ls[j] 0).trans
    (map_strand_layerSegments ls[j] j).symm)
  simp only [List.getElem?_map, hσ, Option.map_some] at h1
  obtain ⟨σ', h2, h3⟩ := Option.map_eq_some_iff.1 h1.symm
  simp [hσ, segmentBase, segmentAt, hl, h2, h3, length_parallelStrands]

/-- **The word of a cable** without ends fits on no strands and leaves none. -/
theorem fits_cableWord (T : FramedTangle r [] []) (m : Fin r → ℕ) :
    Fits 0 (cableWord T.layers (segmentBase T.layers m)) ∧
      wordAfter 0 (cableWord T.layers (segmentBase T.layers m)) = 0 := by
  rw [cableWord_segmentBase]
  exact fits_cabledWord (cableBase m) T.isPath

/-! ### Shifts -/

/-- A sum over levels of two stages each, up to the last of one. -/
theorem sum_map_levels {α β : Type} [AddCommMonoid β] (f : α → β) (x : ℕ → α) (S : List α) :
    (((List.range (S.length + 1)).flatMap fun j => x j :: S[j]?.toList).map f).sum =
      ∑ j ∈ Finset.range (S.length + 1), f (x j) + (S.map f).sum := by
  have h : ∀ n ≤ S.length, (((List.range n).flatMap fun j => x j :: S[j]?.toList).map f).sum =
      ∑ j ∈ Finset.range n, f (x j) + ((S.take n).map f).sum := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hS : S[n]? = some S[n] := List.getElem?_eq_getElem hn
      rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append,
        ih (Nat.le_of_succ_le hn), Finset.sum_range_succ, List.take_add_one, List.map_append,
        List.sum_append, hS]
      simp only [List.flatMap_singleton, hS, Option.toList_some, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      abel
  rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, h _ le_rfl,
    Finset.sum_range_succ]
  simp
  abel

variable {T : FramedTangle r u v} (M : TangleMarking T)

/-- **The shifts of towers of cabled layers** in the normalisation that takes the writhe off the
quantum degrees. -/
theorem TangleMarking.shifts_addShifts (q : Fin r → ℤ) {D : List (List (TangleLayer r))}
    (hD : D.length = T.layers.length) (J : ℕ → List PlanarPiece) :
    stagesHShift (M.addShifts q (normalizedTower (some fun w => (0, w)) (blockTower D J))) =
        -(crossingCount (-1) D.flatten : ℤ) ∧
      stagesQShift (M.addShifts q (normalizedTower (some fun w => (0, w)) (blockTower D J))) =
        -(crossingCount (-1) D.flatten : ℤ) + ∑ i, q i := by
  have hlev : ∑ j ∈ Finset.range (D.length + 1), M.levelShift q j = ∑ i, q i := by
    simp only [levelShift]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq, if_pos]
    exact Finset.mem_range.2 (Nat.lt_succ_of_le ((M.exists_point_strand i).1.trans hD.ge))
  set S := D.map fun ls => TowerStage.balanced (ls.map PlanarPiece.ofLayer) with hS
  have e : D.length = S.length := by simp [hS]
  rw [e] at hlev
  simp only [stagesHShift, stagesQShift, normalizedTower, blockTower, e, ← hS,
    modifyHead_flatMap_range, addShifts_flatMap, sum_map_levels]
  simp only [TowerStage.hShift, TowerStage.qShift, TowerStage.addShift, Option.elim_some,
    Finset.sum_add_distrib, hlev]
  constructor <;>
  · simp only [Finset.sum_range_succ', Nat.succ_ne_zero, if_true, if_false, Finset.sum_const_zero]
    ring

/-! ### Stages -/

/-- Shifts do not change the words. -/
theorem TangleMarking.map_word_addShifts (q : Fin r → ℤ) (S : List TowerStage) :
    (M.addShifts q S).map TowerStage.word = S.map TowerStage.word := by
  refine List.ext_getElem (by simp [addShifts]) fun j hj hj' => ?_
  simp [addShifts]

theorem map_word_normalizedTower (ν : Option (ℤ → ℤ × ℤ)) (S : List TowerStage) :
    (normalizedTower ν S).map TowerStage.word = S.map TowerStage.word := by
  cases S <;> rfl

/-- The words of the tower of a diagram with empty junctions. -/
theorem map_word_blockTower (D : List (List (TangleLayer r))) :
    (blockTower D fun _ => []).map TowerStage.word =
      (D.flatMap fun ls => [[], ls.map PlanarPiece.ofLayer]) ++ [[]] := by
  have h : ∀ D : List (List (TangleLayer r)), ((List.range (D.length + 1)).flatMap fun j =>
      [] :: (D[j]?.map (List.map PlanarPiece.ofLayer)).toList) =
        (D.flatMap fun ls => [[], ls.map PlanarPiece.ofLayer]) ++ [[]] := by
    intro D
    induction D with
    | nil => rfl
    | cons ls D ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.flatMap_cons, List.append_assoc, ← ih]
      rfl
  rw [← h, blockTower, List.map_flatMap]
  refine List.flatMap_congr fun j _ => ?_
  cases hj : D[j]? <;> simp [hj, TowerStage.balanced]

variable (t : Fin r → ℤ) (m : Fin r → ℕ) (ν : Option (ℤ → ℤ × ℤ))

theorem TangleMarking.map_word_colourTower : (M.colourTower t m ν).map TowerStage.word =
    ((cabledLayers T.layers (segmentBase T.layers m)).flatMap fun ls =>
      [[], ls.map PlanarPiece.ofLayer]) ++ [[]] := by
  rw [colourTower, map_word_addShifts, map_word_normalizedTower, cableTower, map_word_blockTower]

/-- The lists `f x` with an empty list below each and at the end, up to one of these. -/
theorem flatten_take_levels {α β : Type} (f : α → List β) : ∀ (D : List α) (j : ℕ),
    j ≤ D.length → ∀ i ≤ 1, (((D.flatMap fun x => [[], f x]) ++ [[]]).take (2 * j + i)).flatten =
      ((D.take j).map f).flatten
  | [], 0, _, 0, _ => rfl
  | [], 0, _, 1, _ => rfl
  | _ :: _, 0, _, 0, _ => rfl
  | _ :: _, 0, _, 1, _ => rfl
  | x :: D, j + 1, hj, i, hi => by
    have ih := flatten_take_levels f D j (Nat.le_of_succ_le_succ hj) i hi
    rw [show 2 * (j + 1) + i = 2 * j + i + 1 + 1 by ring]
    exact congrArg (f x ++ ·) ih

/-- The stages of the level number `j` are an empty junction and the layer of this number. -/
theorem TangleMarking.stagesWord_take_colourTower {j : ℕ} (hj : j ≤ T.layers.length) {i : ℕ}
    (hi : i ≤ 1) : stagesWord ((M.colourTower t m ν).take (2 * j + i)) =
      (((cabledLayers T.layers (segmentBase T.layers m)).take j).map
        (List.map PlanarPiece.ofLayer)).flatten := by
  rw [stagesWord, List.flatMap_def, List.map_take, M.map_word_colourTower]
  exact flatten_take_levels _ _ _ (by simpa using hj) i hi

/-- **The stages make up the word of the cable.** -/
theorem TangleMarking.stagesWord_colourTower :
    stagesWord (M.colourTower t m ν) = cableWord T.layers (segmentBase T.layers m) := by
  have h := M.stagesWord_take_colourTower t m ν le_rfl le_rfl
  rw [List.take_of_length_le, List.take_of_length_le (by simp)] at h
  · rw [h, cableWord, List.map_flatten]
  · have e : (cabledLayers T.layers (segmentBase T.layers m)).length = T.layers.length := by simp
    rw [← List.length_map TowerStage.word, M.map_word_colourTower, List.length_append,
      List.length_flatMap, ← e]
    generalize cabledLayers T.layers (segmentBase T.layers m) = D
    simp [mul_comm 2]

/-- Below the stages of the level number `j` are as many pieces as below this layer of the cable. -/
theorem TangleMarking.stageOffset_colourTower {j : ℕ} (hj : j ≤ T.layers.length) {i : ℕ}
    (hi : i ≤ 1) : stageOffset (M.colourTower t m ν) (2 * j + i) =
      cableLevel T.layers (segmentBase T.layers m) j := by
  rw [stageOffset, M.stagesWord_take_colourTower t m ν hj hi, cableLevel, List.length_flatten,
    List.map_map]
  simp [Function.comp_def]

end FoamCat
