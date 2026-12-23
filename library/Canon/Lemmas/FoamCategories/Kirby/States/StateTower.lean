/-
Towers of cables with any crossingless words at their junctions.
-/
import Canon.Lemmas.FoamCategories.Kirby.States.LayerCongr
import Canon.Lemmas.FoamCategories.Kirby.TowerBlocks
import Canon.Lemmas.FoamCategories.Kirby.TowerRows

/-!
# States

A state of a cable has any crossingless word on the bundle of each point of each level and any
multiplicity on each segment.  The towers of a cable with turnbacks at its junctions are states.
A change at one level changes one stage, a change in one layer three.  The classes of maps
between blocks of states are read off the words through the segments: they are free on one from a
block without circles to itself, and to one a saddle away, and blocks with the same words through
their segments are isomorphic.

## Main definitions

* `FoamCat.stateTower`: the tower of a state.
* `FoamCat.IsState`: the words fit the multiplicities.

## Main results

* `FoamCat.levelTower_eq_stateTower`: cables with turnbacks.
* `FoamCat.stateTower_surgery_junction`, `FoamCat.stateTower_surgery_layer`: changes.
* `FoamCat.towerAfter_stateLevels`: the strands below a level.
* `FoamCat.hasFreeHom_stateBlock`, `FoamCat.nonempty_iso_stateBlock`: maps between blocks.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ}

/-- The stage of a state at a level. -/
def stateStage (ls : List (TangleLayer r)) (base : Option (Fin r) → ℕ)
    (P : ℕ → List (ℕ × List PlanarPiece)) (q : ℕ → ℤ) (j : ℕ) : TowerStage :=
  ⟨junctionBalance ls base j, junctionBalance ls base j + q j, sideWord (P j)⟩

/-- The stages that a level contributes to a state. -/
def stateLevel (ls : List (TangleLayer r)) (base : Option (Fin r) → ℕ) (μ : ℕ × ℕ → ℕ)
    (P : ℕ → List (ℕ × List PlanarPiece)) (q : ℕ → ℤ) (j : ℕ) : List TowerStage :=
  stateStage ls base P q j :: (ls[j]?).elim [] fun l => [layerStage μ l j]

/-- **The tower of a state**: at every level the words `P j` side by side, shifted by `q j`, and
cabled layers with the multiplicities `μ` between. -/
def stateTower (ls : List (TangleLayer r)) (base : Option (Fin r) → ℕ) (μ : ℕ × ℕ → ℕ)
    (P : ℕ → List (ℕ × List PlanarPiece)) (q : ℕ → ℤ) : List TowerStage :=
  (List.range (ls.length + 1)).flatMap (stateLevel ls base μ P q)

/-- The words of a state lie between the multiplicities on the two sides of their levels. -/
structure IsState (u : List Bool) (ls : List (TangleLayer r)) (base : Option (Fin r) → ℕ)
    (μ : ℕ × ℕ → ℕ) (P : ℕ → List (ℕ × List PlanarPiece)) : Prop where
  bottoms_eq : ∀ j ≤ ls.length, sideBottoms (P j) = belowMultiplicities u ls base μ j
  tops_eq : ∀ j ≤ ls.length, sideTops (P j) = aboveMultiplicities u ls base μ j
  fits : ∀ j ≤ ls.length, IsSide (P j)
  planar : ∀ j ≤ ls.length, ∀ p ∈ P j, wordCrossings p.2 = 0

variable {u v : List Bool} {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ}
  {μ μ' : ℕ × ℕ → ℕ} {P P' : ℕ → List (ℕ × List PlanarPiece)} {q q' : ℕ → ℤ}

/-- Turnbacks at junctions have no crossings. -/
theorem wordCrossings_rowPieces {a : ℕ} {w : List (TangleStrand r)} {A B : List ℕ} :
    ∀ p ∈ rowPieces a w A B, wordCrossings p.2 = 0 := by
  intro p hp
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hp
  simp only [slotWord, turnback]
  split_ifs <;> rfl

/-- **Cables with turnbacks are states.** -/
theorem levelTower_eq_stateTower {a : ℕ}
    (h : ∀ j ≤ ls.length, IsTurnRow a (levelWord u ls j) (belowMultiplicities u ls base μ j)
      (aboveMultiplicities u ls base μ j)) :
    let R := fun j => rowPieces a (levelWord u ls j) (belowMultiplicities u ls base μ j)
      (aboveMultiplicities u ls base μ j)
    levelTower u ls base μ a q = stateTower ls base μ R q ∧ IsState u ls base μ R := by
  intro R
  refine ⟨?_, fun j hj => (rowPieces_spec (h j hj)).2.1, fun j hj => (rowPieces_spec (h j hj)).2.2,
    fun j hj => (rowPieces_spec (h j hj)).1, fun j _ => wordCrossings_rowPieces⟩
  rw [levelTower]
  refine List.flatMap_congr fun j hj => ?_
  have hj' : j ≤ ls.length := Nat.lt_succ_iff.1 (List.mem_range.1 hj)
  simp only [levelStages, stateLevel, stateStage, junctionStage, R,
    ← rowWord_eq_sideWord (h j hj')]
  rfl

/-- A level of a state sees its words, its shift and the multiplicities of its layer. -/
theorem stateLevel_congr {j : ℕ} (hP : P j = P' j) (hq : q j = q' j)
    (hμ : ∀ s, μ (j, s) = μ' (j, s)) :
    stateLevel ls base μ P q j = stateLevel ls base μ' P' q' j := by
  simp only [stateLevel, stateStage, hP, hq]
  congr 1
  cases ls[j]? with
  | none => simp only [Option.elim_none]
  | some l => exact congrArg (· :: []) (layerStage_congr l hμ)

theorem length_flatMap_stateLevel : ∀ {j : ℕ}, j ≤ ls.length →
    ((List.range j).flatMap (stateLevel ls base μ P q)).length = 2 * j
  | 0, _ => rfl
  | j + 1, hj => by
    rw [List.range_succ, List.flatMap_append, List.length_append,
      length_flatMap_stateLevel (Nat.le_of_succ_le hj), List.flatMap_singleton, stateLevel,
      List.getElem?_eq_getElem hj]
    simp only [Option.elim_some, List.length_cons, List.length_nil]
    omega

/-- **A change at one level changes one stage.** -/
theorem stateTower_surgery_junction {j : ℕ} (hj : j ≤ ls.length)
    (hP : ∀ i, i ≠ j → P i = P' i) (hq : ∀ i, i ≠ j → q i = q' i) :
    ∃ pre post : List TowerStage, pre.length = 2 * j ∧
      pre = (List.range j).flatMap (stateLevel ls base μ P q) ∧
      stateTower ls base μ P q = pre ++ stateStage ls base P q j :: post ∧
      stateTower ls base μ P' q' = pre ++ stateStage ls base P' q' j :: post := by
  have e : List.range (ls.length + 1) =
      List.range j ++ j :: List.range' (j + 1) (ls.length - j) := by
    rw [List.range_eq_range', List.range_eq_range', show ls.length + 1 = j + (ls.length - j + 1) by
      omega, ← List.range'_append_1, List.range'_succ, Nat.zero_add]
  have hlow : (List.range j).flatMap (stateLevel ls base μ P' q') =
      (List.range j).flatMap (stateLevel ls base μ P q) :=
    List.flatMap_congr fun i hi => (stateLevel_congr (hP i (List.mem_range.1 hi).ne)
      (hq i (List.mem_range.1 hi).ne) fun _ => rfl).symm
  have hhigh : (List.range' (j + 1) (ls.length - j)).flatMap (stateLevel ls base μ P' q') =
      (List.range' (j + 1) (ls.length - j)).flatMap (stateLevel ls base μ P q) :=
    List.flatMap_congr fun i hi => by
      have : j + 1 ≤ i := (List.mem_range'_1.mp hi).1
      exact (stateLevel_congr (hP i (by omega)) (hq i (by omega)) fun _ => rfl).symm
  refine ⟨_, ((ls[j]?).elim [] fun l => [layerStage μ l j]) ++
    (List.range' (j + 1) (ls.length - j)).flatMap (stateLevel ls base μ P q),
    length_flatMap_stateLevel hj, rfl, ?_, ?_⟩
  · simp [stateTower, e, stateLevel]
  · rw [← hlow, ← hhigh]
    simp [stateTower, e, stateLevel]

/-- **A change in one layer changes three stages.** -/
theorem stateTower_surgery_layer {j : ℕ} (hj : j < ls.length)
    (hP : ∀ i, i ≠ j → i ≠ j + 1 → P i = P' i) (hq : ∀ i, i ≠ j → i ≠ j + 1 → q i = q' i)
    (hμ : ∀ i s, i ≠ j → μ (i, s) = μ' (i, s)) :
    ∃ pre post : List TowerStage, pre.length = 2 * j ∧
      pre = (List.range j).flatMap (stateLevel ls base μ P q) ∧
      stateTower ls base μ P q = pre ++ stateStage ls base P q j :: layerStage μ ls[j] j ::
        stateStage ls base P q (j + 1) :: post ∧
      stateTower ls base μ' P' q' = pre ++ stateStage ls base P' q' j :: layerStage μ' ls[j] j ::
        stateStage ls base P' q' (j + 1) :: post := by
  have hlow : (List.range j).flatMap (stateLevel ls base μ' P' q') =
      (List.range j).flatMap (stateLevel ls base μ P q) :=
    List.flatMap_congr fun i hi => by
      have := List.mem_range.1 hi
      exact (stateLevel_congr (hP i (by omega) (by omega)) (hq i (by omega) (by omega))
        fun s => hμ i s (by omega)).symm
  have hhigh : (List.range' (j + 2) (ls.length - (j + 1))).flatMap (stateLevel ls base μ' P' q') =
      (List.range' (j + 2) (ls.length - (j + 1))).flatMap (stateLevel ls base μ P q) :=
    List.flatMap_congr fun i hi => by
      have : j + 2 ≤ i := (List.mem_range'_1.mp hi).1
      exact (stateLevel_congr (hP i (by omega) (by omega)) (hq i (by omega) (by omega))
        fun s => hμ i s (by omega)).symm
  have hup : ((ls[j + 1]?).elim [] fun l => [layerStage μ' l (j + 1)]) =
      (ls[j + 1]?).elim [] fun l => [layerStage μ l (j + 1)] := by
    cases ls[j + 1]? with
    | none => simp only [Option.elim_none]
    | some l => exact congrArg (· :: []) (layerStage_congr l fun s => (hμ _ s (by omega)).symm)
  refine ⟨_, ((ls[j + 1]?).elim [] fun l => [layerStage μ l (j + 1)]) ++
    (List.range' (j + 2) (ls.length - (j + 1))).flatMap (stateLevel ls base μ P q),
    length_flatMap_stateLevel hj.le, rfl, ?_, ?_⟩
  · simp [stateTower, range_eq_append_pair hj, stateLevel, List.getElem?_eq_getElem hj]
  · rw [← hlow, ← hhigh, ← hup]
    simp [stateTower, range_eq_append_pair hj, stateLevel, List.getElem?_eq_getElem hj]

/-- Every level of a layer has as many segments as the layer. -/
theorem segmentCount_eq (l : TangleLayer r) (j : ℕ) :
    segmentCount l = (layerSegments l j).length := by
  obtain ⟨p, piece, w⟩ := l
  rcases piece with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals simp [segmentCount, layerSegments]

/-- The two levels of a layer fit it. -/
theorem IsState.layerSides (h : IsState u ls base μ P) {j : ℕ} (hj : j < ls.length) :
    IsLayerSides ls[j] (fun s => μ (j, s)) (P j) (P (j + 1)) where
  tops_eq := by
    rw [h.tops_eq j hj.le, aboveMultiplicities, List.getElem?_eq_getElem hj, Option.elim_some]
  bottoms_eq := by
    rw [h.bottoms_eq (j + 1) hj, belowMultiplicities, List.getElem?_eq_getElem hj,
      Option.elim_some]
  fits_below := h.fits j hj.le
  fits_above := h.fits (j + 1) hj
  planar_above := h.planar (j + 1) hj
  planar_below := h.planar j hj.le

variable {l : TangleLayer r} {j : ℕ}

/-- The word of three stages around a layer. -/
theorem word_stateBlock :
    (stateStage ls base P q j).word ++ (layerStage μ l j).word ++
        (stateStage ls base P q (j + 1)).word =
      sideBlock (fun t => ((layerSegments l j)[t]?).elim [] fun σ =>
          parallelStrands (μ (j, t)) σ.strand) l (P j) (P (j + 1)) :=
  rfl

/-- The strands above a layer between two levels. -/
theorem wordAfter_stateBlock (h : IsLayerSides l (fun s => μ (j, s)) (P j) (P (j + 1))) :
    wordAfter (sideBottoms (P j)).sum
        ((stateStage ls base P q j).word ++ (layerStage μ l j).word ++
          (stateStage ls base P q (j + 1)).word) =
      (sideTops (P (j + 1))).sum := by
  have e := wordAfter_cableLayer
    (fun t => ((layerSegments l j)[t]?).elim [] fun σ => parallelStrands (μ (j, t)) σ.strand) l
  rw [map_length_layerParallels (map_bottomSlots _ j),
    map_length_layerParallels (map_topSlots _ j), ← h.tops_eq, ← h.bottoms_eq] at e
  rw [word_stateBlock, sideBlock, wordAfter_append, wordAfter_append,
    (fits_sideWord h.fits_below).2, e, (fits_sideWord h.fits_above).2]

/-- **The strands below a level.** -/
theorem towerAfter_stateLevels (h : IsState u ls base μ P) (hbase : base none = 1) :
    ∀ {j : ℕ}, j ≤ ls.length →
      towerAfter u.length ((List.range j).flatMap (stateLevel ls base μ P q)) =
        (sideBottoms (P j)).sum
  | 0, _ => by
    simp [h.bottoms_eq 0 (Nat.zero_le _), towerAfter, belowMultiplicities, levelWord,
      Function.comp_def, hbase]
  | j + 1, hj => by
    have e := wordAfter_cableLayer
      (fun t => ((layerSegments ls[j] j)[t]?).elim [] fun σ =>
        parallelStrands (μ (j, t)) σ.strand) ls[j]
    rw [map_length_layerParallels (map_bottomSlots _ j),
      map_length_layerParallels (map_topSlots _ j), ← (h.layerSides hj).tops_eq,
      ← (h.layerSides hj).bottoms_eq] at e
    rw [List.range_succ, List.flatMap_append, towerAfter_append,
      towerAfter_stateLevels h hbase (Nat.le_of_succ_le hj)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, stateLevel,
      List.getElem?_eq_getElem hj, Option.elim_some, towerAfter, stateStage, layerStage,
      TowerStage.balanced]
    rw [(fits_sideWord (h.fits j (Nat.le_of_succ_le hj))).2]
    exact e

/-- The shifts of three stages of a state, with half of the crossings added back. -/
theorem shift_stateBlock (h : IsLayerSides l (fun s => μ (j, s)) (P j) (P (j + 1))) :
    let x := stateStage ls base P q j
    let y := layerStage μ l j
    let z := stateStage ls base P q (j + 1)
    z.hShift + y.hShift + x.hShift + (wordCrossings (x.word ++ y.word ++ z.word) / 2 : ℕ) =
        junctionBalance ls base j + junctionBalance ls base (j + 1) ∧
      z.qShift + y.qShift + x.qShift + (wordCrossings (x.word ++ y.word ++ z.word) / 2 : ℕ) =
        junctionBalance ls base j + junctionBalance ls base (j + 1) + (q j + q (j + 1)) := by
  intro x y z
  have hc : wordCrossings (x.word ++ y.word ++ z.word) = wordCrossings y.word := by
    rw [wordCrossings_append, wordCrossings_append,
      show wordCrossings x.word = 0 from wordCrossings_sideWord h.planar_below,
      show wordCrossings z.word = 0 from wordCrossings_sideWord h.planar_above, Nat.zero_add,
      Nat.add_zero]
  have hh : y.hShift = -((wordCrossings y.word / 2 : ℕ) : ℤ) := rfl
  have hq : y.qShift = -((wordCrossings y.word / 2 : ℕ) : ℤ) := rfl
  have hx : x.hShift = junctionBalance ls base j := rfl
  have hx' : x.qShift = junctionBalance ls base j + q j := rfl
  have hz : z.hShift = junctionBalance ls base (j + 1) := rfl
  have hz' : z.qShift = junctionBalance ls base (j + 1) + q (j + 1) := rfl
  rw [hc, hh, hq, hx, hx', hz, hz']
  omega

variable {n c : ℕ} {k : Type} [CommRing k]
  (h : IsLayerSides l (fun s => μ (j, s)) (P j) (P (j + 1)))
  (h' : IsLayerSides l (fun s => μ' (j, s)) (P' j) (P' (j + 1)))
  (hn : (sideBottoms (P j)).sum = n) (hn' : (sideBottoms (P' j)).sum = n)
  (hb : towerAfter n [stateStage ls base P q j, layerStage μ l j,
    stateStage ls base P q (j + 1)] = c)
  (hb' : towerAfter n [stateStage ls base P' q' j, layerStage μ' l j,
    stateStage ls base P' q' (j + 1)] = c)

omit h h' hn hn' hb hb' in
/-- The strands above three stages. -/
theorem towerAfter_three (m : ℕ) (x y z : TowerStage) :
    towerAfter m [x, y, z] = wordAfter m (x.word ++ y.word ++ z.word) := by
  rw [wordAfter_append, wordAfter_append]
  rfl

omit hb hb' in
include h h' hn hn' in
/-- The normal forms of two blocks. -/
theorem stateBlock_normal :
    (∀ t < segmentCount l, (((layerSegments l j)[t]?).elim [] fun σ =>
      parallelStrands (μ (j, t)) σ.strand).length = μ (j, t)) ∧
    WordMove n ((stateStage ls base P q j).word ++ (layerStage μ l j).word ++
        (stateStage ls base P q (j + 1)).word) (layerNormal l (layerThrough l (P j) (P (j + 1)))) ∧
      WordMove n ((stateStage ls base P' q' j).word ++ (layerStage μ' l j).word ++
        (stateStage ls base P' q' (j + 1)).word)
        (layerNormal l (layerThrough l (P' j) (P' (j + 1)))) := by
  have he : ∀ ν : ℕ × ℕ → ℕ, ∀ t < segmentCount l, (((layerSegments l j)[t]?).elim [] fun σ =>
      parallelStrands (ν (j, t)) σ.strand).length = ν (j, t) := fun ν t ht =>
    length_layerParallels (μ := ν) (segmentCount_eq l j ▸ ht)
  exact ⟨he μ, hn ▸ (wordMove_layerNormal h (he μ)).1, hn' ▸ (wordMove_layerNormal h' (he μ')).1⟩

include h h' hn hn' hb hb'

/-- **Blocks whose words through their segments move into each other**, with the same shifts, are
isomorphic. -/
theorem nonempty_iso_stateBlock
    (hT : SideMove (layerThrough l (P j) (P (j + 1))) (layerThrough l (P' j) (P' (j + 1))))
    (hq : q j + q (j + 1) = q' j + q' (j + 1)) :
    Nonempty (toHtpy.obj (castTop hb (towerComplex k n [stateStage ls base P q j,
        layerStage μ l j, stateStage ls base P q (j + 1)])).1 ≅
      toHtpy.obj (castTop hb' (towerComplex k n [stateStage ls base P' q' j,
        layerStage μ' l j, stateStage ls base P' q' (j + 1)])).1) := by
  obtain ⟨-, m, m'⟩ := stateBlock_normal (q := q) (q' := q') (base := base) (ls := ls) h h' hn hn'
  obtain ⟨sh, sq⟩ := shift_stateBlock (ls := ls) (base := base) (q := q) h
  obtain ⟨sh', sq'⟩ := shift_stateBlock (ls := ls) (base := base) (q := q') h'
  have hc := hT.layerNormal (l := l) (wordMove_layerNormal h' fun t ht =>
    length_layerParallels (μ := μ') (segmentCount_eq l j ▸ ht)).2.1
  rw [(wordMove_layerNormal h fun t ht =>
    length_layerParallels (μ := μ) (segmentCount_eq l j ▸ ht)).2.2.trans hn] at hc
  exact nonempty_iso_block (m.trans (hc.trans m'.symm)) hb hb'
    ((towerAfter_three _ _ _ _).symm.trans hb) (sh.trans sh'.symm) (by rw [sq, sq', hq])

/-- **A block without circle and one with equivalent words through its segments**: the classes of
maps are free on one in both directions. -/
theorem hasFreeHom_stateBlock
    (hT : SideMove (layerThrough l (P j) (P (j + 1))) (layerThrough l (P' j) (P' (j + 1))))
    (hfree : ∀ p ∈ layerThrough l (P j) (P (j + 1)), IsCapsCups p.1 p.2)
    (hq : q j + q (j + 1) = q' j + q' (j + 1)) :
    HasFreeHom (castTop hb (towerComplex k n [stateStage ls base P q j, layerStage μ l j,
          stateStage ls base P q (j + 1)]))
        (castTop hb' (towerComplex k n [stateStage ls base P' q' j, layerStage μ' l j,
          stateStage ls base P' q' (j + 1)])) ∧
      HasFreeHom (castTop hb' (towerComplex k n [stateStage ls base P' q' j, layerStage μ' l j,
          stateStage ls base P' q' (j + 1)]))
        (castTop hb (towerComplex k n [stateStage ls base P q j, layerStage μ l j,
          stateStage ls base P q (j + 1)])) := by
  obtain ⟨he, m, m'⟩ := stateBlock_normal (q := q) (q' := q') (base := base) (ls := ls) h h' hn hn'
  obtain ⟨-, hs, hN⟩ := wordMove_layerNormal h he
  have hf := isCircleFree_layerNormal (l := l) (by simp [layerThrough]) hs hfree
  rw [hN.trans hn] at hf
  obtain ⟨sh, sq⟩ := shift_stateBlock (ls := ls) (base := base) (q := q) h
  obtain ⟨sh', sq'⟩ := shift_stateBlock (ls := ls) (base := base) (q := q') h'
  have hc := hT.layerNormal (l := l) (wordMove_layerNormal h' fun t ht =>
    length_layerParallels (μ := μ') (segmentCount_eq l j ▸ ht)).2.1
  rw [hN.trans hn] at hc
  have hstep := (hf.of_move m).isStepWord k (m'.trans (hc.symm.trans m.symm))
  have c₁ := (towerAfter_three _ _ _ _).symm.trans hb
  have c₂ := (towerAfter_three _ _ _ _).symm.trans hb'
  exact ⟨hasFreeHom_block hstep hb hb' c₁ c₂ (sh.trans sh'.symm) (by rw [sq, sq']; omega),
    hasFreeHom_block hstep.symm hb' hb c₂ c₁ (sh'.trans sh.symm) (by rw [sq, sq']; omega)⟩

end FoamCat

end
