/-
States cut at a level, with a stage of any word in the middle.
-/
import Canon.Lemmas.FoamCategories.Kirby.States.StateTower

/-!
# A stage in the middle of a level

A band and the turnbacks that meet it do not lie side by side, so the junction of its level is
cut into three stages: the words of one state below, a middle stage, the words of another state
above.  A change in a layer below the level changes three stages below the middle one, a change
in a layer above it three stages above.

## Main definitions

* `FoamCat.middleTower`: two states cut at a level, with a stage between.
* `FoamCat.IsMiddle`: the halves and the middle stage fit.

## Main results

* `FoamCat.take_stateTower`, `FoamCat.drop_stateTower`: the two halves of a state.
* `FoamCat.middleTower_surgery_below`, `FoamCat.middleTower_surgery_above`: changes of a layer.
* `FoamCat.IsMiddle.towerAfter_eq`: the strands above.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} (ls : List (TangleLayer r)) (base : Option (Fin r) → ℕ)

/-- **A tower with a middle stage**: the state `P` up to the level `j`, the stage `γ`, and the
state `P'` from the level `j` on. -/
def middleTower (μ : ℕ × ℕ → ℕ) (P : ℕ → List (ℕ × List PlanarPiece)) (q : ℕ → ℤ)
    (γ : TowerStage) (P' : ℕ → List (ℕ × List PlanarPiece)) (q' : ℕ → ℤ) (j : ℕ) :
    List TowerStage :=
  (stateTower ls base μ P q).take (2 * j + 1) ++
    γ :: (stateTower ls base μ P' q').drop (2 * j)

variable {ls base} {μ μ' : ℕ × ℕ → ℕ} {P P' Q Q' : ℕ → List (ℕ × List PlanarPiece)}
  {q q' s s' : ℕ → ℤ} {γ : TowerStage} {i j : ℕ}

/-- The stages up to the junction at a level. -/
theorem take_stateTower (hj : j ≤ ls.length) :
    (stateTower ls base μ P q).take (2 * j + 1) =
      (List.range j).flatMap (stateLevel ls base μ P q) ++ [stateStage ls base P q j] := by
  obtain ⟨pre, post, hlen, hpre, e, -⟩ := stateTower_surgery_junction (μ := μ) (base := base)
    (P := P) (P' := P) (q := q) (q' := q) hj (fun _ _ => rfl) fun _ _ => rfl
  subst hpre
  rw [e, List.take_append, List.take_of_length_le (by omega), hlen]
  simp

/-- The stages from the junction at a level on. -/
theorem drop_stateTower (hj : j ≤ ls.length) :
    (stateTower ls base μ P q).drop (2 * j) =
      (List.range' j (ls.length + 1 - j)).flatMap (stateLevel ls base μ P q) := by
  have e : List.range (ls.length + 1) = List.range j ++ List.range' j (ls.length + 1 - j) := by
    rw [List.range_eq_range', List.range_eq_range',
      show ls.length + 1 = j + (ls.length + 1 - j) by omega, ← List.range'_append_1, Nat.zero_add,
      Nat.add_sub_cancel_left]
  rw [stateTower, e, List.flatMap_append, List.drop_append,
    List.drop_of_length_le (by rw [length_flatMap_stateLevel hj]),
    length_flatMap_stateLevel hj]
  simp

/-- The lower half sees only the levels and layers up to the cut. -/
theorem take_stateTower_congr (hj : j ≤ ls.length) (hP : ∀ i ≤ j, P i = Q i)
    (hq : ∀ i ≤ j, q i = s i) (hμ : ∀ i t, i < j → μ (i, t) = μ' (i, t)) :
    (stateTower ls base μ P q).take (2 * j + 1) =
      (stateTower ls base μ' Q s).take (2 * j + 1) := by
  rw [take_stateTower hj, take_stateTower hj]
  congr 1
  · exact List.flatMap_congr fun i hi => stateLevel_congr (hP i (List.mem_range.1 hi).le)
      (hq i (List.mem_range.1 hi).le) fun t => hμ i t (List.mem_range.1 hi)
  · simp [stateStage, hP j le_rfl, hq j le_rfl]

/-- The upper half sees only the levels and layers from the cut on. -/
theorem drop_stateTower_congr (hj : j ≤ ls.length) (hP : ∀ i, j ≤ i → P i = Q i)
    (hq : ∀ i, j ≤ i → q i = s i) (hμ : ∀ i t, j ≤ i → μ (i, t) = μ' (i, t)) :
    (stateTower ls base μ P q).drop (2 * j) = (stateTower ls base μ' Q s).drop (2 * j) := by
  rw [drop_stateTower hj, drop_stateTower hj]
  exact List.flatMap_congr fun i hi => by
    have h : j ≤ i := (List.mem_range'_1.mp hi).1
    exact stateLevel_congr (hP i h) (hq i h) fun t => hμ i t h

/-- **A change in a layer below the cut** changes three stages below the middle one. -/
theorem middleTower_surgery_below (hj : j ≤ ls.length) (hi : i < j)
    (hP : ∀ l, l ≠ i → l ≠ i + 1 → P l = Q l) (hq : ∀ l, l ≠ i → l ≠ i + 1 → q l = s l)
    (hμ : ∀ l t, l ≠ i → μ (l, t) = μ' (l, t)) :
    ∃ post : List TowerStage,
      middleTower ls base μ P q γ P' q' j =
        (List.range i).flatMap (stateLevel ls base μ P q) ++ ([stateStage ls base P q i,
          layerStage μ (ls[i]'(by omega)) i, stateStage ls base P q (i + 1)] ++ post) ∧
      middleTower ls base μ' Q s γ P' q' j =
        (List.range i).flatMap (stateLevel ls base μ P q) ++ ([stateStage ls base Q s i,
          layerStage μ' (ls[i]'(by omega)) i, stateStage ls base Q s (i + 1)] ++ post) := by
  obtain ⟨pre, post, hlen, hpre, e, e'⟩ := stateTower_surgery_layer (μ := μ) (μ' := μ')
    (base := base) (P := P) (P' := Q) (q := q) (q' := s) (j := i)
    (show i < ls.length by omega) hP hq
    fun l t hl => hμ l t hl
  subst hpre
  have ht : ((List.range i).flatMap (stateLevel ls base μ P q)).take (2 * j + 1) =
      (List.range i).flatMap (stateLevel ls base μ P q) :=
    List.take_of_length_le (by omega)
  refine ⟨post.take (2 * (j - (i + 1))) ++ γ :: (stateTower ls base μ P' q').drop (2 * j), ?_, ?_⟩
  · rw [middleTower, e, List.take_append, ht, hlen,
      show 2 * j + 1 - 2 * i = 2 * (j - (i + 1)) + 3 by omega]
    simp
  · rw [middleTower, e', List.take_append, ht, hlen,
      show 2 * j + 1 - 2 * i = 2 * (j - (i + 1)) + 3 by omega,
      drop_stateTower_congr (μ := μ') (μ' := μ) (Q := P') (s := q') hj (fun _ _ => rfl)
        (fun _ _ => rfl) fun l t hl => (hμ l t (by omega)).symm]
    simp

/-- **A change in a layer above the cut** changes three stages above the middle one. -/
theorem middleTower_surgery_above (hi : j ≤ i) (hil : i < ls.length)
    (hP : ∀ l, l ≠ i → l ≠ i + 1 → P' l = Q' l) (hq : ∀ l, l ≠ i → l ≠ i + 1 → q' l = s' l)
    (hμ : ∀ l t, l ≠ i → μ (l, t) = μ' (l, t)) :
    ∃ post : List TowerStage,
      middleTower ls base μ P q γ P' q' j =
        ((List.range j).flatMap (stateLevel ls base μ P q) ++ [stateStage ls base P q j, γ] ++
          (List.range' j (i - j)).flatMap (stateLevel ls base μ P' q')) ++
        ([stateStage ls base P' q' i, layerStage μ ls[i] i,
          stateStage ls base P' q' (i + 1)] ++ post) ∧
      middleTower ls base μ' P q γ Q' s' j =
        ((List.range j).flatMap (stateLevel ls base μ P q) ++ [stateStage ls base P q j, γ] ++
          (List.range' j (i - j)).flatMap (stateLevel ls base μ P' q')) ++
        ([stateStage ls base Q' s' i, layerStage μ' ls[i] i,
          stateStage ls base Q' s' (i + 1)] ++ post) := by
  obtain ⟨pre, post, hlen, hpre, e, e'⟩ := stateTower_surgery_layer (μ := μ) (μ' := μ')
    (base := base) (P := P') (P' := Q') (q := q') (q' := s') (j := i) hil hP hq
    fun l t hl => hμ l t hl
  subst hpre
  have hd : ((List.range i).flatMap (stateLevel ls base μ P' q')).drop (2 * j) =
      (List.range' j (i - j)).flatMap (stateLevel ls base μ P' q') := by
    have h : List.range i = List.range j ++ List.range' j (i - j) := by
      rw [List.range_eq_range', List.range_eq_range',
        show i = j + (i - j) by omega, ← List.range'_append_1, Nat.zero_add,
        Nat.add_sub_cancel_left]
    rw [h, List.flatMap_append, List.drop_append,
      List.drop_of_length_le (by rw [length_flatMap_stateLevel (by omega)]),
      length_flatMap_stateLevel (by omega)]
    simp
  refine ⟨post, ?_, ?_⟩
  · rw [middleTower, e, take_stateTower (by omega), List.drop_append, hd, hlen,
      show 2 * j - 2 * i = 0 by omega]
    simp
  · rw [middleTower, e', take_stateTower_congr (μ := μ') (μ' := μ) (Q := P) (s := q) (by omega)
      (fun _ _ => rfl) (fun _ _ => rfl) fun l t hl => (hμ l t (by omega)).symm,
      take_stateTower (by omega), List.drop_append, hd, hlen,
      show 2 * j - 2 * i = 0 by omega]
    simp

/-- **The strands through consecutive levels.** -/
theorem towerAfter_levelsBetween (n : ℕ) : ∀ {d : ℕ}, j + d ≤ ls.length →
    (∀ l (_ : j ≤ l) (hl : l < j + d) (hl' : l < ls.length),
      IsLayerSides ls[l] (fun t => μ (l, t)) (P l) (P (l + 1))) →
    (sideBottoms (P j)).sum = n →
    towerAfter n ((List.range' j d).flatMap (stateLevel ls base μ P q)) =
      (sideBottoms (P (j + d))).sum
  | 0, _, _, h0 => by simpa [towerAfter] using h0.symm
  | d + 1, hd, h, h0 => by
    have hs := h (j + d) (by omega) (by omega) (by omega)
    rw [List.range'_1_concat, List.flatMap_append, towerAfter_append,
      towerAfter_levelsBetween n (by omega) (fun l a b c => h l a (by omega) c) h0,
      List.flatMap_singleton, stateLevel, List.getElem?_eq_getElem (by omega), Option.elim_some]
    have e := wordAfter_cableLayer
      (fun t => ((layerSegments ls[j + d] (j + d))[t]?).elim [] fun σ =>
        parallelStrands (μ (j + d, t)) σ.strand) ls[j + d]
    rw [map_length_layerParallels (map_bottomSlots _ _),
      map_length_layerParallels (map_topSlots _ _), ← hs.tops_eq, ← hs.bottoms_eq] at e
    simp only [towerAfter, stateStage, layerStage, TowerStage.balanced]
    rw [(fits_sideWord hs.fits_below).2]
    exact e

variable (ls) in
/-- **The halves and the middle stage fit**: each half is a state on its layers, and the middle
stage leads from the top of the lower junction to the bottom of the upper one. -/
structure IsMiddle (n b : ℕ) (μ : ℕ × ℕ → ℕ) (P P' : ℕ → List (ℕ × List PlanarPiece))
    (γ : TowerStage) (j : ℕ) : Prop where
  pos : 0 < j
  lt : j < ls.length
  start : (sideBottoms (P 0)).sum = n
  lower : ∀ l, l < j → ∀ hl : l < ls.length,
    IsLayerSides ls[l] (fun t => μ (l, t)) (P l) (P (l + 1))
  middle : wordAfter (sideTops (P j)).sum γ.word = (sideBottoms (P' j)).sum
  upper : ∀ l, j ≤ l → ∀ hl : l < ls.length,
    IsLayerSides ls[l] (fun t => μ (l, t)) (P' l) (P' (l + 1))
  finish : (sideTops (P' ls.length)).sum = b

variable {n b : ℕ} (h : IsMiddle ls n b μ P P' γ j)

include h

/-- The strands above the levels below the cut. -/
theorem IsMiddle.towerAfter_below (hi : i ≤ j) :
    towerAfter n ((List.range i).flatMap (stateLevel ls base μ P q)) = (sideBottoms (P i)).sum := by
  have := towerAfter_levelsBetween (base := base) (q := q) n (j := 0) (d := i)
    (μ := μ) (P := P) (by have := h.lt; omega)
    (fun l _ hl hl' => h.lower l (by omega) hl') h.start
  rwa [← List.range_eq_range', Nat.zero_add] at this

/-- The strands above the middle stage. -/
theorem IsMiddle.towerAfter_middle :
    towerAfter n ((List.range j).flatMap (stateLevel ls base μ P q) ++
      [stateStage ls base P q j, γ]) = (sideBottoms (P' j)).sum := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := h.pos; omega⟩
  have hs := h.lower i (by omega) (by have := h.lt; omega)
  rw [towerAfter_append, h.towerAfter_below le_rfl]
  simp only [towerAfter, stateStage]
  rw [(fits_sideWord hs.fits_above).2, h.middle]

/-- The strands above the levels above the cut. -/
theorem IsMiddle.towerAfter_above (hi : j ≤ i) (hil : i ≤ ls.length) :
    towerAfter n (((List.range j).flatMap (stateLevel ls base μ P q) ++
      [stateStage ls base P q j, γ]) ++
        (List.range' j (i - j)).flatMap (stateLevel ls base μ P' q')) =
      (sideBottoms (P' i)).sum := by
  rw [towerAfter_append, h.towerAfter_middle, towerAfter_levelsBetween _ (by omega)
    (fun l hl _ hl' => h.upper l hl hl') rfl, Nat.add_sub_cancel' hi]

/-- **The strands above the tower.** -/
theorem IsMiddle.towerAfter_eq : towerAfter n (middleTower ls base μ P q γ P' q' j) = b := by
  have hj := h.lt
  have hs := h.upper (ls.length - 1) (by omega) (by omega)
  have e : (List.range' j (ls.length + 1 - j)).flatMap (stateLevel ls base μ P' q') =
      (List.range' j (ls.length - j)).flatMap (stateLevel ls base μ P' q') ++
        [stateStage ls base P' q' ls.length] := by
    rw [show ls.length + 1 - j = (ls.length - j) + 1 by omega, List.range'_1_concat,
      List.flatMap_append, List.flatMap_singleton, show j + (ls.length - j) = ls.length by omega,
      stateLevel, List.getElem?_eq_none le_rfl]
    rfl
  have hfit : IsSide (P' ls.length) := by
    have := hs.fits_above
    rwa [show ls.length - 1 + 1 = ls.length by omega] at this
  rw [middleTower, take_stateTower hj.le, drop_stateTower hj.le, e, ← h.finish,
    show (List.range j).flatMap (stateLevel ls base μ P q) ++ [stateStage ls base P q j] ++
        γ :: ((List.range' j (ls.length - j)).flatMap (stateLevel ls base μ P' q') ++
          [stateStage ls base P' q' ls.length]) =
      (((List.range j).flatMap (stateLevel ls base μ P q) ++ [stateStage ls base P q j, γ]) ++
        (List.range' j (ls.length - j)).flatMap (stateLevel ls base μ P' q')) ++
          [stateStage ls base P' q' ls.length] by simp,
    towerAfter_append, h.towerAfter_above hj.le le_rfl]
  exact (fits_sideWord hfit).2

end FoamCat

end
