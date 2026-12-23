/-
The tower of a cable, cut at the two ends of a region of a move.
-/
import Canon.Lemmas.FoamCategories.Kirby.CableSurgery
import Canon.Lemmas.FoamCategories.Kirby.CabledLayerMoves
import Canon.Lemmas.FoamCategories.Kirby.Invariance.LiftedRegion

/-!
# The tower of a cable around a region

A cable tower is its lowest junction followed by pairs of a layer and the junction above it.  Where
the multiplicities of a run of layers depend only on the names of a lift of these layers, the
inner junctions are straight, the layers carry the words of the cabled lift and the junctions at
the two ends are rows of turnbacks.  Pairs outside the run see only their own layers, so two
diagrams that differ in a run have the same pairs below and above it.

## Main definitions

* `FoamCat.stagePairs`: the pairs of some consecutive layers.
* `FoamCat.regionStages`: the stages between the two ends of a cabled region.

## Main results

* `FoamCat.levelTower_eq_stagePairs`: the tower as pairs.
* `FoamCat.stagePairs_congr`: pairs that see the same.
* `FoamCat.stagePairs_region`: the pairs of a region.
-/

open Diagram.Layered BarNatan

noncomputable section

namespace FoamCat

variable {r r' : ℕ}

/-- Maps of strands keep the numbering of the points below. -/
theorem bottomSlots_mapLayer (f : TangleStrand r' → TangleStrand r) (l : TangleLayer r') :
    bottomSlots (mapLayer f l) = bottomSlots l := by
  obtain ⟨p, e | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact e.elim
  all_goals simp [bottomSlots, mapLayer, mapPiece, Piece.cap, Piece.cup, Piece.cross]

/-- Renaming keeps the numbering of the points below. -/
theorem bottomSlots_renameLayer (ρ : Option (Fin r') → Option (Fin r)) (l : TangleLayer r') :
    bottomSlots (renameLayer ρ l) = bottomSlots l :=
  bottomSlots_mapLayer _ l

/-- Maps of strands keep the numbering of the points above. -/
theorem topSlots_mapLayer (f : TangleStrand r' → TangleStrand r) (l : TangleLayer r') :
    topSlots (mapLayer f l) = topSlots l := by
  obtain ⟨p, e | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact e.elim
  all_goals simp [topSlots, mapLayer, mapPiece, Piece.cap, Piece.cup, Piece.cross]

/-- Renaming keeps the numbering of the points above. -/
theorem topSlots_renameLayer (ρ : Option (Fin r') → Option (Fin r)) (l : TangleLayer r') :
    topSlots (renameLayer ρ l) = topSlots l :=
  topSlots_mapLayer _ l

/-- The multiplicities at the points below a layer, named by it. -/
theorem map_bottomSlots_eq (w : Option (Fin r) → ℕ) (f : ℕ → ℕ) (l : TangleLayer r) (j : ℕ)
    (h : ∀ s σ, (layerSegments l j)[s]? = some σ → f s = w σ.strand.1) :
    (bottomSlots l).map f = (l.dom TangleStrand.reverse PEmpty.elim).map fun x => w x.1 := by
  have key := map_bottomSlots l j
  have hlen := congrArg List.length key
  simp only [List.length_map] at hlen
  refine List.ext_getElem (by simpa using hlen) fun i h₁ h₂ => ?_
  have hi := List.getElem_of_eq key (i := i) (by simpa using h₁)
  simp only [List.getElem_map, Option.map_eq_some_iff] at hi ⊢
  obtain ⟨σ, hσ, e⟩ := hi
  rw [h _ σ hσ, e]

/-- The multiplicities at the points above a layer, named by it. -/
theorem map_topSlots_eq (w : Option (Fin r) → ℕ) (f : ℕ → ℕ) (l : TangleLayer r) (j : ℕ)
    (h : ∀ s σ, (layerSegments l j)[s]? = some σ → f s = w σ.strand.1) :
    (topSlots l).map f = (l.cod TangleStrand.reverse PEmpty.elim).map fun x => w x.1 := by
  have key := map_topSlots l j
  have hlen := congrArg List.length key
  simp only [List.length_map] at hlen
  refine List.ext_getElem (by simpa using hlen) fun i h₁ h₂ => ?_
  have hi := List.getElem_of_eq key (i := i) (by simpa using h₁)
  simp only [List.getElem_map, Option.map_eq_some_iff] at hi ⊢
  obtain ⟨σ, hσ, e⟩ := hi
  rw [h _ σ hσ, e]

/-- The stage of a layer sees its shape and multiplicities only. -/
theorem layerStage_mapLayer (f : TangleStrand r' → TangleStrand r) (μ : ℕ × ℕ → ℕ)
    (l : TangleLayer r') (j : ℕ) : layerStage μ (mapLayer f l) j = layerStage μ l j := by
  have hseg : (layerSegments (mapLayer f l) j).map Segment.strand =
      ((layerSegments l j).map Segment.strand).map f := by
    rw [map_strand_layerSegments, map_strand_layerSegments]
    obtain ⟨p, e | x | x | ⟨x, y, o⟩, q⟩ := l
    · exact e.elim
    all_goals simp [mapLayer, mapPiece, Piece.cap, Piece.cup, Piece.cross]
  have hlen : ∀ s, (((layerSegments (mapLayer f l) j)[s]?).elim []
        fun σ => parallelStrands (μ (j, s)) σ.strand).length =
      (((layerSegments l j)[s]?).elim [] fun σ => parallelStrands (μ (j, s)) σ.strand).length := by
    intro s
    have := congrArg (·[s]?) hseg
    simp only [List.getElem?_map] at this
    cases h₁ : (layerSegments (mapLayer f l) j)[s]? <;>
      cases h₂ : (layerSegments l j)[s]? <;> simp_all [parallelStrands]
    split <;> split <;> simp
  refine congrArg TowerStage.balanced ?_
  obtain ⟨p, e | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact e.elim
  all_goals
    simp only [mapLayer, mapPiece, Piece.cap, Piece.cup, Piece.cross] at hlen ⊢
    simp only [map_ofLayer_cableLayer_cap, map_ofLayer_cableLayer_cup,
      map_ofLayer_cableLayer_cross, hlen, leftCount, List.length_map]

/-- The stage of a layer does not see the names of its components. -/
theorem layerStage_renameLayer (ρ : Option (Fin r') → Option (Fin r)) (μ : ℕ × ℕ → ℕ)
    (l : TangleLayer r') (j : ℕ) : layerStage μ (renameLayer ρ l) j = layerStage μ l j :=
  layerStage_mapLayer (renameStrand ρ) μ l j

/-- The stage of a layer does not see its height. -/
theorem layerStage_moved {μ μ' : ℕ × ℕ → ℕ} (l : TangleLayer r) {j j' : ℕ}
    (h : ∀ s, μ (j, s) = μ' (j', s)) : layerStage μ l j = layerStage μ' l j' := by
  have hs : ∀ s, ((layerSegments l j)[s]?).map Segment.strand =
      ((layerSegments l j')[s]?).map Segment.strand := fun s => by
    rw [← List.getElem?_map, ← List.getElem?_map, map_strand_layerSegments,
      map_strand_layerSegments]
  have he : (fun s => ((layerSegments l j)[s]?).elim [] fun σ =>
        parallelStrands (μ (j, s)) σ.strand) =
      fun s => ((layerSegments l j')[s]?).elim [] fun σ => parallelStrands (μ' (j', s)) σ.strand :=
    funext fun s => by
      have := hs s
      cases h₁ : (layerSegments l j)[s]? <;> cases h₂ : (layerSegments l j')[s]? <;>
        simp_all
  rw [layerStage, layerStage, he]

/-- **The stage of a layer named by a lift** is the balanced word of the lift. -/
theorem layerStage_eq_balanced (w : Option (Fin r) → ℕ) (μ : ℕ × ℕ → ℕ) (l : TangleLayer r)
    (j : ℕ) (h : ∀ s σ, (layerSegments l j)[s]? = some σ → μ (j, s) = w σ.strand.1) :
    layerStage μ l j = .balanced (cabledWord w [l]) := by
  refine congrArg TowerStage.balanced ?_
  rw [map_ofLayer_cableLayer w _ l j fun s σ hs => ?_]
  · simp [cabledWord]
  · rw [hs, Option.elim_some, ← h s σ hs]
    unfold parallelStrands
    split <;> simp

section Pairs

variable (u : List Bool) (ls : List (TangleLayer r)) (base : Option (Fin r) → ℕ)
  (μ : ℕ × ℕ → ℕ) (a : ℕ) (q : ℕ → ℤ)

/-- The layers from `j` on, `d` of them, each with the junction above it. -/
def stagePairs (j d : ℕ) : List TowerStage :=
  (List.range' j d).flatMap fun i =>
    (ls[i]?).elim [] fun l => [layerStage μ l i, junctionStage u ls base μ a q (i + 1)]

/-- Pairs of stages along concatenated ranges of layers. -/
theorem stagePairs_add (j d e : ℕ) :
    stagePairs u ls base μ a q j (d + e) =
      stagePairs u ls base μ a q j d ++ stagePairs u ls base μ a q (j + d) e := by
  rw [stagePairs, ← List.range'_append_1, List.flatMap_append]
  rfl

/-- The number of stages along `d` layers. -/
theorem length_stagePairs : ∀ {d j : ℕ}, j + d ≤ ls.length →
    (stagePairs u ls base μ a q j d).length = 2 * d
  | 0, _, _ => rfl
  | d + 1, j, h => by
    rw [stagePairs, List.range'_succ, List.flatMap_cons,
      List.getElem?_eq_getElem (show j < ls.length by omega), Option.elim_some, List.length_append,
      ← stagePairs, length_stagePairs (d := d) (j := j + 1) (by omega)]
    simp only [List.length_cons, List.length_nil]
    omega

/-- **A cable tower** is its lowest junction and the pairs above. -/
theorem levelTower_eq_stagePairs : levelTower u ls base μ a q =
    junctionStage u ls base μ a q 0 :: stagePairs u ls base μ a q 0 ls.length := by
  have key : ∀ n, n ≤ ls.length → (List.range n).flatMap (levelStages u ls base μ a q) ++
      [junctionStage u ls base μ a q n] =
        junctionStage u ls base μ a q 0 :: stagePairs u ls base μ a q 0 n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [stagePairs_add, ← List.cons_append, ← ih (by omega), List.range_succ,
        List.flatMap_append, List.flatMap_singleton, levelStages, stagePairs]
      simp [List.getElem?_eq_getElem (show n < ls.length by omega)]
  rw [levelTower, ← key _ le_rfl, List.range_succ, List.flatMap_append,
    List.flatMap_singleton, levelStages, List.getElem?_eq_none le_rfl]
  rfl

end Pairs

section Congr

variable {u : List Bool} {ls ls' : List (TangleLayer r)} {base : Option (Fin r) → ℕ}
  {μ μ' : ℕ × ℕ → ℕ} {a : ℕ} {q q' : ℕ → ℤ}

/-- Junctions over the same layer that see the same above. -/
theorem junctionStage_succ_congr {i i' : ℕ} (hl : ls[i]? = ls'[i']?)
    (hb : ∀ s, μ (i, s) = μ' (i', s))
    (ha : aboveMultiplicities u ls base μ (i + 1) = aboveMultiplicities u ls' base μ' (i' + 1))
    (hq : q (i + 1) = q' (i' + 1)) :
    junctionStage u ls base μ a q (i + 1) = junctionStage u ls' base μ' a q' (i' + 1) := by
  have hw : levelWord u ls (i + 1) = levelWord u ls' (i' + 1) := by simp only [levelWord, hl]
  have hB : belowMultiplicities u ls base μ (i + 1) =
      belowMultiplicities u ls' base μ' (i' + 1) := by
    simp only [belowMultiplicities, hl, hb]
  simp only [junctionStage, junctionBalance, Nat.add_one_ne_zero, if_false, hw, hB, ha, hq]

/-- The same layers above see the same. -/
theorem aboveMultiplicities_congr {i i' : ℕ} (hl : ls[i]? = ls'[i']?)
    (hw : ls[i]? = none → levelWord u ls i = levelWord u ls' i')
    (ha : ∀ s, μ (i, s) = μ' (i', s)) :
    aboveMultiplicities u ls base μ i = aboveMultiplicities u ls' base μ' i' := by
  rcases h : ls[i]? with _ | l
  · simp only [aboveMultiplicities, h, ← hl, Option.elim_none, hw h]
  · simp only [aboveMultiplicities, h, ← hl, Option.elim_some, ha]

/-- **Pairs that see the same layers are the same.** -/
theorem stagePairs_congr {d j j' : ℕ} (hl : ∀ i < d, ls[j + i]? = ls'[j' + i]?)
    (hμ : ∀ i < d, ∀ s, μ (j + i, s) = μ' (j' + i, s))
    (ha : ∀ i < d, aboveMultiplicities u ls base μ (j + i + 1) =
      aboveMultiplicities u ls' base μ' (j' + i + 1))
    (hq : ∀ i < d, q (j + i + 1) = q' (j' + i + 1)) :
    stagePairs u ls base μ a q j d = stagePairs u ls' base μ' a q' j' d := by
  rw [stagePairs, stagePairs, List.range'_eq_map_range (s := j),
    List.range'_eq_map_range (s := j'), List.flatMap_map, List.flatMap_map]
  refine List.flatMap_congr fun i hi => ?_
  rw [List.mem_range] at hi
  simp only [hl i hi]
  cases ls'[j' + i]? with
  | none => simp only [Option.elim_none]
  | some l =>
    simp only [Option.elim_some]
    rw [junctionStage_succ_congr (hl i hi) (hμ i hi) (ha i hi) (hq i hi)]
    rw [layerStage_moved l (hμ i hi)]

end Congr

/-- The stages between the two ends of a cabled region. -/
def regionStages (w : Option (Fin r) → ℕ) : List (TangleLayer r) → List TowerStage
  | [] => []
  | [l] => [.balanced (cabledWord w [l])]
  | l :: l' :: L => .balanced (cabledWord w [l]) :: (0, 0, []) :: regionStages w (l' :: L)

/-- **The pairs of a region** named by a lift. -/
theorem stagePairs_region {u : List Bool} {ls : List (TangleLayer r)}
    {base : Option (Fin r) → ℕ} {μ : ℕ × ℕ → ℕ} {a : ℕ} {q : ℕ → ℤ}
    {ρ : Option (Fin r') → Option (Fin r)} {w : Option (Fin r') → ℕ} :
    ∀ {L : List (TangleLayer r')} {P Q : List (TangleStrand r')} {j : ℕ}, L ≠ [] →
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q →
      (∀ i < L.length, ls[j + i]? = (L[i]?).map (renameLayer ρ)) →
      (∀ i s σ, segmentAt L (i, s) = some σ → μ (j + i, s) = w σ.strand.1) →
      (∀ i, 0 < i → i < L.length → q (j + i) = 0) →
      stagePairs u ls base μ a q j L.length =
          regionStages w L ++ [junctionStage u ls base μ a q (j + L.length)] ∧
        aboveMultiplicities u ls base μ j = P.map (fun x => w x.1) ∧
        belowMultiplicities u ls base μ (j + L.length) = Q.map (fun x => w x.1)
  | [], _, _, _, h, _, _, _, _ => absurd rfl h
  | l :: L, P, Q, j, _, ⟨hP, hpath⟩, hls, hμ, hq => by
    have h0 : ls[j]? = some (renameLayer ρ l) := by simpa using hls 0 (by simp)
    have hseg : ∀ s σ, (layerSegments l j)[s]? = some σ → μ (j, s) = w σ.strand.1 := by
      intro s σ hσ
      have hs := congrArg (·[s]?) (map_strand_layerSegments l 0)
      have hs' := congrArg (·[s]?) (map_strand_layerSegments l j)
      simp only [List.getElem?_map] at hs hs'
      rw [hσ, ← hs] at hs'
      obtain ⟨τ, hτ, e⟩ := Option.map_eq_some_iff.1 hs'.symm
      rw [← e]
      simpa using hμ 0 s τ (by simpa [segmentAt] using hτ)
    have hpair : stagePairs u ls base μ a q j 1 =
        [TowerStage.balanced (cabledWord w [l]), junctionStage u ls base μ a q (j + 1)] := by
      simp [stagePairs, h0, layerStage_renameLayer, layerStage_eq_balanced w μ l j hseg]
    have habove : aboveMultiplicities u ls base μ j = P.map (fun x => w x.1) := by
      simp only [aboveMultiplicities, h0, Option.elim_some, bottomSlots_renameLayer]
      rw [hP, map_bottomSlots_eq w _ l j hseg]
    have hbelow : belowMultiplicities u ls base μ (j + 1) =
        (l.cod TangleStrand.reverse PEmpty.elim).map (fun x => w x.1) := by
      simp only [belowMultiplicities, h0, Option.elim_some, topSlots_renameLayer]
      rw [map_topSlots_eq w _ l j hseg]
    rcases L with _ | ⟨l', L⟩
    · obtain rfl : _ = Q := hpath
      exact ⟨hpair.trans rfl, habove, hbelow⟩
    obtain ⟨ih₁, ih₂, ih₃⟩ := stagePairs_region (ls := ls) (j := j + 1) (by simp) hpath
      (fun i hi => by
        have := hls (i + 1) (by simpa using hi)
        rwa [List.getElem?_cons_succ, ← Nat.add_assoc, Nat.add_right_comm] at this)
      (fun i s σ hσ => by
        have hs := congrArg (·[s]?) (map_strand_layerSegments ((l' :: L)[i]?.getD l) i)
        have hs' := congrArg (·[s]?) (map_strand_layerSegments ((l' :: L)[i]?.getD l) (i + 1))
        simp only [segmentAt, Option.bind_eq_some_iff] at hσ
        obtain ⟨l'', hl'', hσ⟩ := hσ
        simp only [hl'', Option.getD_some, List.getElem?_map] at hs hs'
        rw [hσ, ← hs'] at hs
        obtain ⟨τ, hτ, e⟩ := Option.map_eq_some_iff.1 hs.symm
        rw [← e]
        have := hμ (i + 1) s τ (by simp [segmentAt, hl'', hτ])
        rwa [← Nat.add_assoc, Nat.add_right_comm] at this)
      fun i hi hi' => by
        have := hq (i + 1) (by omega) (by simpa using hi')
        rwa [← Nat.add_assoc, Nat.add_right_comm] at this
    refine ⟨?_, habove, by rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]; exact ih₃⟩
    have hmid : junctionStage u ls base μ a q (j + 1) = (0, 0, []) := by
      have hw : (levelWord u ls (j + 1)).zip ((belowMultiplicities u ls base μ (j + 1)).zip
          (aboveMultiplicities u ls base μ (j + 1))) = (levelWord u ls (j + 1)).zip
          ((belowMultiplicities u ls base μ (j + 1)).zip
            (belowMultiplicities u ls base μ (j + 1))) := by rw [ih₂, hbelow]
      simp only [junctionStage, junctionBalance, Nat.add_one_ne_zero, if_false,
        hq 1 Nat.one_pos (by simp), hw, junctionWord_eq_nil _ _ _ fun z hz => eq_of_mem_zip_zip hz,
        add_zero]
    rw [List.length_cons, show (l' :: L).length + 1 = 1 + (l' :: L).length by omega,
      stagePairs_add, hpair, ih₁, hmid, ← Nat.add_assoc]
    rfl

end FoamCat

end
