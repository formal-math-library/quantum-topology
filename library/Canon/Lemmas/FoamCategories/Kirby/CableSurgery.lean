import Canon.Lemmas.FoamCategories.Kirby.CableTyping

/-!
# Changing the multiplicities in one layer of a cable

The tower of a cable has a junction at every level and a stage for every layer.  A junction sees
the multiplicities only of the segments in the layers on its two sides, and the stage of a layer
only those of its own segments.  So a change of the multiplicities in one layer changes three
consecutive stages, and a change of the base only matters through the arcs at the two ends and
the parities.

## Main results

* `FoamCat.levelTower_surgery`: a change in one layer.
-/

open Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u : List Bool} {ls : List (TangleLayer r)}
  {base base' : Option (Fin r) → ℕ} {μ μ' : ℕ × ℕ → ℕ} {a : ℕ} {q q' : ℕ → ℤ}

/-- A level sees the multiplicities of the layers on its two sides only. -/
theorem junctionStage_congr {j : ℕ} (hb : ∀ i, j = i + 1 → ∀ s, μ (i, s) = μ' (i, s))
    (ha : ∀ s, μ (j, s) = μ' (j, s)) (hq : q j = q' j) :
    junctionStage u ls base μ a q j = junctionStage u ls base μ' a q' j := by
  have h1 : belowMultiplicities u ls base μ j = belowMultiplicities u ls base μ' j := by
    cases j with
    | zero => rfl
    | succ i =>
      simp only [belowMultiplicities]
      congr 1
      funext l
      simp only [hb i rfl]
  have h2 : aboveMultiplicities u ls base μ j = aboveMultiplicities u ls base μ' j := by
    simp only [aboveMultiplicities, ha]
  rw [junctionStage, junctionStage, h1, h2, hq]

/-- The stage of a layer sees the multiplicities of its segments only. -/
theorem layerStage_congr (l : TangleLayer r) {j : ℕ} (ha : ∀ s, μ (j, s) = μ' (j, s)) :
    layerStage μ l j = layerStage μ' l j := by
  simp only [layerStage, ha]

/-- A list of levels, split at two consecutive ones. -/
theorem range_eq_append_pair {L j : ℕ} (hj : j < L) :
    List.range (L + 1) = List.range j ++ j :: (j + 1) :: List.range' (j + 2) (L - (j + 1)) := by
  rw [List.range_eq_range', List.range_eq_range',
    show L + 1 = j + (L - (j + 1) + 1 + 1) by omega, ← List.range'_append_1, List.range'_succ,
    List.range'_succ, Nat.zero_add]

theorem length_flatMap_levelStages (base : Option (Fin r) → ℕ) (μ : ℕ × ℕ → ℕ) (a : ℕ)
    (q : ℕ → ℤ) : ∀ {j : ℕ}, j ≤ ls.length →
      ((List.range j).flatMap (levelStages u ls base μ a q)).length = 2 * j
  | 0, _ => rfl
  | j + 1, hj => by
    rw [List.range_succ, List.flatMap_append, List.length_append,
      length_flatMap_levelStages base μ a q (Nat.le_of_succ_le hj), List.flatMap_singleton,
      levelStages, List.getElem?_eq_getElem hj]
    simp only [Option.elim_some, List.length_cons, List.length_nil]
    omega

/-- **A change of the multiplicities and shifts in one layer changes three stages.**  The towers
agree below the level `j` and above the level `j + 1`. -/
theorem levelTower_surgery {j : ℕ} (hj : j < ls.length)
    (hμ : ∀ i s, i ≠ j → μ (i, s) = μ' (i, s)) (hq : ∀ i, i ≠ j → i ≠ j + 1 → q i = q' i) :
    ∃ pre post : List TowerStage, pre.length = 2 * j ∧
      levelTower u ls base μ a q = pre ++ [junctionStage u ls base μ a q j,
        layerStage μ ls[j] j, junctionStage u ls base μ a q (j + 1)] ++ post ∧
      levelTower u ls base μ' a q' = pre ++ [junctionStage u ls base μ' a q' j,
        layerStage μ' ls[j] j, junctionStage u ls base μ' a q' (j + 1)] ++ post := by
  let above : ℕ → List TowerStage := fun i => (ls[i]?).elim [] fun l => [layerStage μ l i]
  refine ⟨(List.range j).flatMap (levelStages u ls base μ a q),
    above (j + 1) ++ (List.range' (j + 2) (ls.length - (j + 1))).flatMap
      (levelStages u ls base μ a q), length_flatMap_levelStages _ _ _ _ hj.le, ?_, ?_⟩
  · rw [levelTower, range_eq_append_pair hj]
    simp [List.flatMap_append, levelStages, List.getElem?_eq_getElem hj, above]
  · have hlow : (List.range j).flatMap (levelStages u ls base μ a q) =
        (List.range j).flatMap (levelStages u ls base μ' a q') := by
      refine List.flatMap_congr fun i hi => ?_
      rw [List.mem_range] at hi
      rw [levelStages, levelStages, junctionStage_congr (μ' := μ') (q' := q')
        (fun i' _ s => hμ i' s (by omega)) (fun s => hμ i s (by omega))
        (hq i (by omega) (by omega))]
      congr 1
      cases ls[i]? with
      | none => simp only [Option.elim_none]
      | some l => exact congrArg (· :: []) (layerStage_congr l fun s => hμ i s (by omega))
    have hup : above (j + 1) = (ls[j + 1]?).elim [] fun l => [layerStage μ' l (j + 1)] := by
      simp only [above]
      cases ls[j + 1]? with
      | none => simp only [Option.elim_none]
      | some l => exact congrArg (· :: []) (layerStage_congr l fun s => hμ _ s (by omega))
    have hhigh : (List.range' (j + 2) (ls.length - (j + 1))).flatMap
        (levelStages u ls base μ a q) = (List.range' (j + 2) (ls.length - (j + 1))).flatMap
        (levelStages u ls base μ' a q') := by
      refine List.flatMap_congr fun i hi => ?_
      have : j + 2 ≤ i := (List.mem_range'_1.mp hi).1
      rw [levelStages, levelStages, junctionStage_congr (μ' := μ') (q' := q')
        (fun i' hi' s => hμ i' s (by omega)) (fun s => hμ i s (by omega))
        (hq i (by omega) (by omega))]
      congr 1
      cases ls[i]? with
      | none => simp only [Option.elim_none]
      | some l => exact congrArg (· :: []) (layerStage_congr l fun s => hμ i s (by omega))
    rw [levelTower, range_eq_append_pair hj, hlow, hup, hhigh]
    simp [List.flatMap_append, levelStages, List.getElem?_eq_getElem hj]

/-- The crossings of odd multiplicities depend on the parities only. -/
theorem oddCrossings_congr (h : ∀ c, Odd (base c) ↔ Odd (base' c)) :
    oddCrossings base ls = oddCrossings base' ls := by
  simp only [oddCrossings, h]

/-- The segments of a layer begin and end at one of its two levels. -/
theorem segment_levels {l : TangleLayer r} {j : ℕ} {σ : Segment r} (h : σ ∈ layerSegments l j) :
    (σ.tail.1 = j ∨ σ.tail.1 = j + 1) ∧ (σ.head.1 = j ∨ σ.head.1 = j + 1) := by
  obtain ⟨p, piece, q⟩ := l
  rcases piece with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals
    simp only [layerSegments, List.mem_append, List.mem_mapIdx, List.mem_cons, List.not_mem_nil,
      or_false] at h
  all_goals rcases h with (⟨i, hi, rfl⟩ | h) | ⟨i, hi, rfl⟩
  all_goals try (rcases h with rfl | rfl)
  all_goals unfold Segment.ofUpward
  all_goals split <;> simp

namespace TangleMarking

variable {v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)
  (tX : Fin r → ℤ) (mX : Fin r → ℕ) (i : Fin r)

/-- Without segments that carry an annulus the tower is that of the colours. -/
theorem turnbackTower_nil (a : ℕ) : M.turnbackTower tX mX i [] a 0 = M.colourTower tX mX := by
  rw [turnbackTower_eq, colourTower_eq]
  simp only [List.not_mem_nil, if_false, add_zero, ite_self]
  rw [levelTower, levelTower]
  refine List.flatMap_congr fun j hj => ?_
  rw [List.mem_range] at hj
  rw [levelStages, levelStages]
  congr 1
  obtain ⟨hdom, -⟩ := levelWord_eq T.isPath
  set base := cableBase mX with hbase
  set μ := segmentBase T.layers mX with hμ
  have hrow : ∀ (i : ℕ) (l : TangleLayer r), T.layers[i]? = some l →
      ∀ (slots : List ℕ) (w : List (TangleStrand r)),
      slots.map (fun s => ((layerSegments l i)[s]?).map fun σ => σ.strand.1) =
        w.map (fun x => some x.1) → slots.map (fun s => μ (i, s)) = w.map fun x => base x.1 := by
    intro i l hl slots w hw
    have h2 := congrArg (List.map fun o : Option (Option (Fin r)) => o.elim 0 base) hw
    simp only [List.map_map, Function.comp_def, Option.elim_some] at h2
    rw [← h2]
    refine List.map_congr_left fun s _ => ?_
    simp only [hμ, segmentBase, segmentAt, hl, Option.bind_some]
    cases (layerSegments l i)[s]? <;> rfl
  have hbelow : belowMultiplicities u T.layers base μ j =
      (levelWord u T.layers j).map fun x => base x.1 := by
    cases j with
    | zero => rfl
    | succ i =>
      have hl := List.getElem?_eq_getElem (show i < T.layers.length by omega)
      simp only [belowMultiplicities, levelWord, hl, Option.elim_some]
      exact hrow i _ hl _ _ (map_topSlots _ i)
  have habove : aboveMultiplicities u T.layers base μ j =
      (levelWord u T.layers j).map fun x => base x.1 := by
    cases hl : T.layers[j]? with
    | none => simp [aboveMultiplicities, hl]
    | some l =>
      simp only [aboveMultiplicities, hl, Option.elim_some, hdom j l hl]
      exact hrow j l hl _ _ (map_bottomSlots _ j)
  simp only [junctionStage, hbelow, habove,
    junctionWord_eq_nil _ _ _ fun z hz => eq_of_mem_zip_zip hz]

/-- Two parallels more on the whole way round a component. -/
theorem segmentBase_path {mX mY : Fin r → ℕ} (hi : mY i = mX i + 2)
    (hne : ∀ c, c ≠ i → mY c = mX c) (s : ℕ × ℕ) :
    segmentBase T.layers mX s + (if s ∈ M.path i then 2 else 0) = segmentBase T.layers mY s := by
  obtain ⟨⟨-, -, hpath, -⟩, hall⟩ := M.isCircuit i
  cases hs : segmentAt T.layers s with
  | none =>
    rw [if_neg fun hmem => by
      obtain ⟨σ, hσ, -⟩ := hpath s hmem
      simp [hs] at hσ]
    simp [segmentBase, hs]
  | some σ =>
    simp only [segmentBase, hs, Option.elim_some]
    by_cases hmem : s ∈ M.path i
    · obtain ⟨σ', hσ', hc⟩ := hpath s hmem
      obtain rfl : σ = σ' := Option.some.inj (hs.symm.trans hσ')
      simp [hc, cableBase, hi, hmem]
    · cases hc : σ.strand.1 with
      | none => simp [cableBase, hmem]
      | some c =>
        have hci : c ≠ i := fun h => hmem (hall s σ hs (h ▸ hc))
        simp [cableBase, hmem, hne c hci]

/-- With the whole way round the component the tower is that of the colours with two circles
more. -/
theorem turnbackTower_path {tY : Fin r → ℤ} {mY : Fin r → ℕ} (a : ℕ)
    (hi : mY i = mX i + 2)
    (hne : ∀ c, c ≠ i → tY c = tX c ∧ mY c = mX c) {δ : ℤ} (hδ : δ = tX i - tY i) :
    M.turnbackTower tX mX i (M.path i) a δ = M.turnbackTower tY mY i [] a 0 := by
  subst hδ
  have hμ := M.segmentBase_path i hi fun c hc => (hne c hc).2
  have hq : (fun c => -tX c + if c = i then tX i - tY i else 0) =
      fun c => -tY c + if c = i then 0 else 0 := by
    funext c
    by_cases hc : c = i
    · subst hc; simp only [if_true]; ring
    · simp [hc, hne c hc]
  have hodd : oddCrossings (cableBase mX) T.layers =
      oddCrossings (cableBase mY) T.layers := by
    refine oddCrossings_congr fun c => ?_
    cases c with
    | none => rfl
    | some c =>
      by_cases hc : c = i
      · subst hc; simp [cableBase, hi, Nat.odd_add]
      · simp [cableBase, hne c hc]
  simp only [turnbackTower_eq, hμ, hq, List.not_mem_nil, if_false, add_zero]
  rw [levelTower, levelTower]
  obtain ⟨hdom, htop⟩ := levelWord_eq T.isPath
  refine List.flatMap_congr fun j hj => ?_
  rw [List.mem_range] at hj
  have hbal : junctionBalance T.layers (cableBase mX) j =
      junctionBalance T.layers (cableBase mY) j := by
    rw [junctionBalance, junctionBalance, hodd]
  have harc : ∀ e : List Bool, (e.map fun b => ((none, b) : TangleStrand r)).map
      (fun x => cableBase mX x.1) =
      (e.map fun b => ((none, b) : TangleStrand r)).map
      (fun x => cableBase mY x.1) := fun e => by
    simp [cableBase, Function.comp_def]
  simp only [levelStages, junctionStage, hbal]
  have hb : ∀ μ, belowMultiplicities u T.layers (cableBase mX) μ j =
      belowMultiplicities u T.layers (cableBase mY) μ j := fun μ => by
    cases j with
    | zero => exact harc u
    | succ i => rfl
  have ha : ∀ μ, aboveMultiplicities u T.layers (cableBase mX) μ j =
      aboveMultiplicities u T.layers (cableBase mY) μ j := fun μ => by
    cases hl : T.layers[j]? with
    | none =>
      obtain rfl : j = T.layers.length := le_antisymm (Nat.lt_succ_iff.1 hj)
        (List.getElem?_eq_none_iff.1 hl)
      simp only [aboveMultiplicities, hl, Option.elim_none, htop]
      exact harc v
    | some l => simp [aboveMultiplicities, hl]
  rw [hb, ha]

/-- The layer of a segment of the way round a component is one of the diagram, and the marked
point is at one of the levels of the first and of the last of them. -/
theorem path_layer {t : ℕ} (ht : t < (M.path i).length) :
    ((M.path i)[t]).1 < T.layers.length ∧
      (t = 0 ∨ t + 1 = (M.path i).length → (M.point i).1 = ((M.path i)[t]).1 ∨
        (M.point i).1 = ((M.path i)[t]).1 + 1) := by
  obtain ⟨⟨hne, -, hpath, hchain⟩, -⟩ := M.isCircuit i
  have hseg : ∀ s σ, segmentAt T.layers s = some σ → s.1 < T.layers.length ∧
      ((σ.tail.1 = s.1 ∨ σ.tail.1 = s.1 + 1) ∧ (σ.head.1 = s.1 ∨ σ.head.1 = s.1 + 1)) := by
    intro s σ hs
    simp only [segmentAt, Option.bind_eq_some_iff] at hs
    obtain ⟨l, hl, hσ⟩ := hs
    exact ⟨(List.getElem?_eq_some_iff.1 hl).1, segment_levels (List.mem_of_getElem? hσ)⟩
  obtain ⟨σ, hσ, -⟩ := hpath _ (List.getElem_mem ht)
  refine ⟨(hseg _ σ hσ).1, fun hor => ?_⟩
  have hpos : 0 < (M.path i).length := List.length_pos_iff.2 hne
  obtain ⟨τ, hτ, -⟩ := hpath _ (List.getElem_mem hpos)
  have hpoint : M.point i = τ.tail := by
    rw [point, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, Option.bind_some, hτ,
      Option.elim_some]
  rw [hpoint]
  rcases hor with rfl | hlast
  · obtain rfl : σ = τ := Option.some.inj (hσ.symm.trans hτ)
    exact (hseg _ σ hσ).2.1
  · have hlen : t + 1 < (M.path i ++ (M.path i).take 1).length := by simp; omega
    obtain ⟨σ', τ', hσ', hτ', hht⟩ := (List.isChain_iff_getElem.1 hchain) t hlen
    rw [List.getElem_append_left ht, hσ] at hσ'
    rw [List.getElem_append_right (by omega)] at hτ'
    simp only [List.getElem_take, hlast, Nat.sub_self, hτ] at hτ'
    obtain rfl := Option.some.inj hσ'
    obtain rfl := Option.some.inj hτ'
    rw [← hht]
    exact (hseg _ σ hσ).2.2

/-- Adding the next segment changes nothing outside its layer. -/
theorem mem_take_succ_iff {L : List (ℕ × ℕ)} {t : ℕ} (ht : t < L.length) {s : ℕ × ℕ}
    (hs : s.1 ≠ L[t].1) : s ∈ L.take (t + 1) ↔ s ∈ L.take t := by
  rw [List.take_succ_eq_append_getElem ht, List.mem_append, List.mem_singleton]
  exact ⟨fun h => h.elim id fun h => absurd (congrArg Prod.fst h) hs, Or.inl⟩

end TangleMarking

end FoamCat

end
