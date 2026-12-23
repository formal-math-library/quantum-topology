/-
The complex of a cable is the Khovanov complex of its oriented diagram.
-/
import Canon.Lemmas.FoamCategories.Kirby.DirectedCable
import Canon.Lemmas.FoamCategories.Kirby.Planar.DirectedDiagram
import Canon.Lemmas.FoamCategories.Kirby.RegionHoms

/-!
# The oriented diagram of a cable

The cable of a framed tangle, its parallels directed alternately, is an oriented tangle diagram.
The complex of the cable, a tower of planar pieces and shifts, is the Khovanov complex of this
diagram.

## Main definitions

* `FoamCat.orientedCable`: the oriented tangle diagram of a cable.

## Main results

* `FoamCat.isDiagram_cableLayers`: the layers of a cable fit together.
* `FoamCat.nonempty_cableTower_homotopyEquiv`: the complex of a cable is the Khovanov complex.
-/

open BarNatan CategoryTheory Diagram.Layered FoamCat.WordIsotopy

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- The strands of the cable with the multiplicities `m` over a word of strands. -/
def cabledStrands (m : Fin r → ℕ) (X : List (TangleStrand r)) : List (TangleStrand r) :=
  directedStrands X (X.map fun x => cableBase m x.1)

/-- Arcs are not multiplied. -/
theorem cabledStrands_arcs (m : Fin r → ℕ) (u : List Bool) :
    cabledStrands m (u.map fun b => (none, b)) = u.map fun b => (none, b) := by
  have h (b : Bool) : parallelStrands 1 (none, b) = [((none, b) : TangleStrand r)] := by
    cases b <;> simp [parallelStrands, TangleStrand.reverse]
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [cabledStrands, directedStrands] at ih
    simp [cabledStrands, directedStrands, cableBase, h] at ih ⊢
    exact ih

variable (T : FramedTangle r u v) (m : Fin r → ℕ)

/-- The layers of the cable. -/
abbrev cableLayers : List (TangleLayer r) :=
  (cabledLayers T.layers (segmentBase T.layers m)).flatten

/-- A layer of the cable is a directed diagram between the cables of its strands. -/
theorem isDiagram_cabledLayer {j : ℕ} (hj : j < T.layers.length) :
    IsDiagram (cabledStrands m (levelWord u T.layers j))
      (cabledLayer T.layers[j] fun s => segmentBase T.layers m (j, s))
      (cabledStrands m (levelWord u T.layers (j + 1))) := by
  have hl : T.layers[j]? = some T.layers[j] := List.getElem?_eq_getElem hj
  have h := isPath_cableLayer T.layers[j] j fun s => segmentBase T.layers m (j, s)
  have ha := (multiplicities_straight T (base := cableBase m) rfl m hj.le).2
  have hb := (multiplicities_straight T (base := cableBase m) rfl m (j := j + 1) hj).1
  have hw : levelWord u T.layers (j + 1) =
      T.layers[j].cod TangleStrand.reverse PEmpty.elim := by rw [levelWord, hl, Option.elim_some]
  rw [aboveMultiplicities, hl, Option.elim_some] at ha
  rw [belowMultiplicities, hl, Option.elim_some] at hb
  rw [ha, hb, ← (levelWord_eq T.isPath).1 j _ hl, ← hw] at h
  have e (s : ℕ) (μ : ℕ) (i : ℕ) : ((layerSegments T.layers[j] i)[s]?).elim []
      (fun σ => parallelStrands μ σ.strand) =
      (((layerSegments T.layers[j] i).map Segment.strand)[s]?).elim [] (parallelStrands μ) := by
    rw [List.getElem?_map]
    cases (layerSegments T.layers[j] i)[s]? <;> rfl
  simp only [e, map_strand_layerSegments] at h
  unfold cabledLayer
  simp only [e, map_strand_layerSegments]
  exact h

/-- **The cable is a directed diagram** with the ends of the tangle. -/
theorem isDiagram_cableLayers :
    IsDiagram (u.map fun b => (none, b)) (cableLayers T m) (v.map fun b => (none, b)) := by
  have h : ∀ j ≤ T.layers.length, IsDiagram (cabledStrands m (levelWord u T.layers 0))
      ((cabledLayers T.layers (segmentBase T.layers m)).take j).flatten
      (cabledStrands m (levelWord u T.layers j)) := fun j hj => by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hl : (cabledLayers T.layers (segmentBase T.layers m))[j]? =
          some (cabledLayer T.layers[j] fun s => segmentBase T.layers m (j, s)) := by
        rw [List.getElem?_zipWith, List.getElem?_map, List.getElem?_range hj,
          List.getElem?_eq_getElem hj]
        rfl
      rw [List.take_add_one, List.flatten_append, hl]
      refine isPath_append_layers (ih (Nat.le_of_succ_le hj)) ?_
      simpa using isDiagram_cabledLayer T m hj
  have := h _ le_rfl
  rwa [(levelWord_eq T.isPath).2, List.take_of_length_le (by simp), cabledStrands_arcs, levelWord,
    cabledStrands_arcs] at this

/-- Stages with empty words between others do not change the word. -/
theorem stagesWord_flatMap_range {x : ℕ → TowerStage} (hx : ∀ j, (x j).word = [])
    (S : List TowerStage) :
    stagesWord ((List.range (S.length + 1)).flatMap fun j => x j :: S[j]?.toList) =
      stagesWord S := by
  induction S using List.reverseRecOn with
  | nil => simp [stagesWord, hx]
  | append_singleton S y ih =>
    have h : ((List.range (S.length + 1)).flatMap fun j => x j :: (S ++ [y])[j]?.toList) =
        ((List.range (S.length + 1)).flatMap fun j => x j :: S[j]?.toList) ++ [y] := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.append_assoc]
      refine congrArg₂ _ (List.flatMap_congr fun j hj => ?_) (by simp)
      rw [List.getElem?_append_left (List.mem_range.1 hj)]
    rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append, h]
    simp only [stagesWord, List.flatMap_append] at ih ⊢
    simp [ih, hx]

/-- The word of the tower of a cable is that of its layers. -/
theorem stagesWord_cableTower :
    stagesWord (cableTower T m) = (cableLayers T m).map .ofLayer := by
  have e : (cabledLayers T.layers (segmentBase T.layers m)).length =
      ((cabledLayers T.layers (segmentBase T.layers m)).map fun ls =>
        TowerStage.balanced (ls.map .ofLayer)).length := (List.length_map _).symm
  rw [cableTower, blockTower]
  simp only [e]
  rw [stagesWord_flatMap_range fun _ => rfl]
  simp [stagesWord, List.map_flatten, List.flatMap_def, TowerStage.balanced,
    Function.comp_def]

/-- Its shifts are those of the Khovanov complex. -/
theorem shifts_cableTower :
    stagesHShift (cableTower T m) = -crossingCount (-1) (cableLayers T m) ∧
      stagesQShift (cableTower T m) =
        crossingCount 1 (cableLayers T m) - 2 * crossingCount (-1) (cableLayers T m) := by
  have e : (cabledLayers T.layers (segmentBase T.layers m)).length =
      ((cabledLayers T.layers (segmentBase T.layers m)).map fun ls =>
        TowerStage.balanced (ls.map .ofLayer)).length := (List.length_map _).symm
  rw [cableTower, blockTower, stagesHShift, stagesQShift]
  simp only [e]
  rw [sum_map_flatMap_range _ _ _ fun j hj => if_neg hj,
    sum_map_flatMap_range _ _ _ fun j hj => if_neg hj]
  exact ⟨sub_add_cancel _ _, sub_add_cancel _ _⟩

/-- **The oriented tangle diagram of a cable**, its parallels directed alternately. -/
abbrev orientedCable : OrientedTangleDiagram
    (strandEnds (r := r) (u.map fun b => (none, b)) (v.map fun b => (none, b))) :=
  directedDiagram (isDiagram_cableLayers T m)

/-- **The complex of a cable is the Khovanov complex of its diagram.** -/
theorem nonempty_cableTower_homotopyEquiv (k : Type) [CommRing k] [Nontrivial k]
    (hN : u.length + towerAfter u.length (cableTower T m) =
      (@strandEnds r (u.map fun b => (none, b)) (v.map fun b => (none, b))).length)
    (lo : LinearOrder (orientedCable T m).Crossing) (so : LinearOrder (orientedCable T m).State) :
    Nonempty (HomotopyEquiv (castEnds hN (towerComplex k u.length (cableTower T m))).1
      (dottedKhovanovComplex k (orientedCable T m) lo so).obj) := by
  have key : ∀ {w : List PlanarPiece} {b : ℕ} (hb : wordAfter u.length w = b) (h q : ℤ)
      (hN : u.length + b = _), w = (cableLayers T m).map .ofLayer →
      h = -crossingCount (-1) (cableLayers T m) →
      q = crossingCount 1 (cableLayers T m) - 2 * crossingCount (-1) (cableLayers T m) →
      Nonempty ((castEnds hN ((castTop hb (wordComplex k u.length w)).shift h q)).1 ≅
        (dottedKhovanovComplex k (orientedCable T m) lo so).obj) := by
    rintro w b rfl h q hN rfl rfl rfl
    exact nonempty_wordComplex_iso_dottedKhovanovComplex k _ (List.length_map _) hN lo so
  obtain ⟨F⟩ := nonempty_stagesIso (k := k) u.length (cableTower T m) rfl (wordAfter_stagesWord _ _)
  obtain ⟨e⟩ := key (wordAfter_stagesWord u.length (cableTower T m)) _ _ hN
    (stagesWord_cableTower T m) (shifts_cableTower T m).1 (shifts_cableTower T m).2
  have cast : ∀ {a b : ℕ} (h : a = b) {X Y : TangleKom k a}, HomotopyEquiv X.1 Y.1 →
      Nonempty (HomotopyEquiv (castEnds h X).1 (castEnds h Y).1) := by
    rintro a b rfl X Y f
    exact ⟨f⟩
  obtain ⟨G⟩ := cast hN F
  exact ⟨G.trans (HomotopyEquiv.ofIso e)⟩

end FoamCat
