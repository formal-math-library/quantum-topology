/-
The word of a tower of parallels.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Storeys
import Canon.Lemmas.FoamCategories.Kirby.CableLevels
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.AnnulusMaps

/-!
# Towers with the word of a cable

The towers of a cable and of a cable with a turn at a marked point consist of the cabled layers and
of stages between them that keep the numbers of strands.  So the crossings and the points of old
parallels have explicit places in their words.

## Main definitions

* `FoamCat.IsCableTower`: such towers.

## Main results

* `FoamCat.TangleMarking.isCableTower_colourTower`, `FoamCat.TangleMarking.isCableTower_movieTower`.
* `FoamCat.IsCableTower.getElem?_crossing`: the pieces of the word that cross.
-/

open Diagram.Layered

namespace FoamCat

/-! ### Old parallels -/

section Old

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {m m' : Fin r → ℕ} {i : Fin r} {a : ℕ}

/-- Without a new pair the parallels keep their places. -/
theorem oldPlace_self (a : ℕ) (x : TangleStrand r) (b n : ℕ) : oldPlace a x b b n = n :=
  if_pos (Or.inl rfl)

/-- The place of an old parallel among those of its strand. -/
theorem oldPlace_laneIndex (ha : a ≤ m i) (hm : m' = Function.update m i (m i + 2)) (j : Fin r)
    (up : Bool) {n : ℕ} (hn : n < m j) : KirbyColour.shiftNumber i a j n < m' j ∧
      oldPlace a (some j, up) (m j) (m' j) (laneIndex (m j) up n) =
        laneIndex (m' j) up (KirbyColour.shiftNumber i a j n) := by
  subst hm
  rcases eq_or_ne j i with rfl | hj
  · simp only [oldPlace, KirbyColour.shiftNumber, KirbyColour.skipPair, laneIndex, turnbackPlace,
      Function.update_self]
    cases up <;> simp <;> split_ifs <;> omega
  · simp [oldPlace, KirbyColour.shiftNumber, hj, hn]

/-- The place of a parallel in a row. -/
theorem rowPlace_map (a : ℕ) (b : Option (Fin r) → ℕ) (f : Option (Fin r) → ℕ) :
    ∀ {w : List (TangleStrand r)} {s : ℕ} {x : TangleStrand r}, w[s]? = some x → ∀ U,
      rowPlace a b w (w.map fun x => f x.1) s U =
        ((w.take s).map fun x => f x.1).sum + oldPlace a x (b x.1) (f x.1) U
  | [], _, _, h, _ => by simp at h
  | x :: w, 0, y, h, U => by
    obtain rfl : x = y := by simpa using h
    simp [rowPlace]
  | x :: w, s + 1, y, h, U => by
    have := rowPlace_map a b f (w := w) (s := s) (x := y) (by simpa using h) U
    simp only [List.map_cons, rowPlace, this, List.take_succ_cons, List.sum_cons]
    ring

/-- The crossing of two parallels in the grid of a layer: its number and its place. -/
theorem oldCrossing_segmentBase {j : ℕ} {pw qw : List (TangleStrand r)} {x y : TangleStrand r}
    {o : Bool} (hl : T.layers[j]? = some (pw, .inr (.inr (.inr (x, y, o))), qw))
    (b : Option (Fin r) → ℕ) (U V : ℕ) :
    let U' := oldPlace a x (b x.1) (cableBase m x.1) U
    let V' := oldPlace a y (b y.1) (cableBase m y.1) V
    oldCrossing a b (segmentBase T.layers m) j pw x y U V =
      ((cableBase m x.1 - 1 - U') * cableBase m y.1 + V',
        cabledWidth (cableBase m) pw + (U' + V')) := by
  obtain ⟨⟨σ, h₁, h₂⟩, τ, h₃, h₄⟩ := segmentAt_cross hl
  have hpw : (List.range pw.length).map (fun s => segmentBase T.layers m (j, s)) =
      pw.map fun x => cableBase m x.1 := by
    have e := (multiplicities_straight T (base := cableBase m) rfl m
      (List.getElem?_eq_some_iff.1 hl).1.le).2
    rw [aboveMultiplicities, hl, (levelWord_eq T.isPath).1 j _ hl] at e
    have e := congrArg (List.take pw.length) e
    simpa [bottomSlots, Layer.dom, Piece.dom, ← List.map_take, List.take_append_of_le_length]
      using e
  simp only [oldCrossing, hpw, cabledWidth]
  simp [segmentBase, h₁, h₃, h₂, h₄]

end Old

/-! ### Words -/

/-- The crossings of a grid. -/
theorem getElem?_grid (o : Bool) {A B U V : ℕ} (hU : U < A) (hV : V < B) :
    (grid o A B)[(A - 1 - U) * B + V]? = some (.cross (U + V) o) := by
  have h := (markedGrid_getElem o (xs := .replicate A true) (ys := .replicate B true) (u := U)
    (v := V) (by simp [hU]) (by simp [hV])).1
  have e := congrArg (Option.map Prod.fst) h
  rw [← List.getElem?_map] at e
  have e' := congrArg (·[(A - 1 - U) * B + V]?)
    (word_markedGrid (o := o) (List.replicate B true) (.replicate A true))
  simp only [List.length_replicate] at e e'
  exact e'.symm.trans e

/-- The pieces of a stage in the word of the tower. -/
theorem getElem?_stagesWord {X : List TowerStage} {n l : ℕ} {s : TowerStage} (hs : X[n]? = some s)
    (hl : l < s.word.length) : (stagesWord X)[l + stageOffset X n]? = s.word[l]? := by
  have e : stagesWord X = stagesWord (X.take n) ++ (s.word ++ stagesWord (X.drop (n + 1))) := by
    obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 hs
    simp only [stagesWord, ← List.flatMap_cons, ← List.flatMap_append, ← List.drop_eq_getElem_cons,
      List.take_append_drop]
  rw [e, stageOffset, List.getElem?_append_right (by omega), Nat.add_sub_cancel,
    List.getElem?_append_left hl]

variable {r : ℕ} {T : FramedTangle r [] []} {m m' : Fin r → ℕ} {X : List TowerStage}

/-- **The tower has the word of a cable up to turnbacks**: its odd stages are the cables of the
layers, and the even ones keep the numbers of strands. -/
structure IsCableTower (T : FramedTangle r [] []) (m : Fin r → ℕ) (X : List TowerStage) : Prop where
  fits : Fits 0 (stagesWord X)
  layer : ∀ j l, T.layers[j]? = some l →
    ∃ s, X[2 * j + 1]? = some s ∧ s.word = layerBlock (cableBase m) l
  level : ∀ j ≤ T.layers.length, (∃ s, X[2 * j]? = some s) ∧
    wordAfter 0 (stagesWord (X.take (2 * j))) =
      cabledWidth (cableBase m) (levelWord [] T.layers j)

/-- The word up to a stage. -/
theorem stagesWord_take_succ {n : ℕ} {s : TowerStage} (h : X[n]? = some s) :
    stagesWord (X.take (n + 1)) = stagesWord (X.take n) ++ s.word := by
  rw [List.take_add_one, h, stagesWord, List.flatMap_append]
  simp [stagesWord]

/-- **Towers of these words**: the stages between the layers keep the numbers of strands. -/
theorem isCableTower_of_words (hl : X.length = 2 * T.layers.length + 1)
    (hJ : ∀ j ≤ T.layers.length, ∀ s, X[2 * j]? = some s →
      Fits (cabledWidth (cableBase m) (levelWord [] T.layers j)) s.word ∧
        wordAfter (cabledWidth (cableBase m) (levelWord [] T.layers j)) s.word =
          cabledWidth (cableBase m) (levelWord [] T.layers j))
    (hB : ∀ j l s, T.layers[j]? = some l → X[2 * j + 1]? = some s →
      s.word = layerBlock (cableBase m) l) : IsCableTower T m X := by
  have hX : ∀ n < 2 * T.layers.length + 1, ∃ s, X[n]? = some s := fun n hn =>
    ⟨_, List.getElem?_eq_getElem (hl.symm ▸ hn)⟩
  have key : ∀ j ≤ T.layers.length, Fits 0 (stagesWord (X.take (2 * j))) ∧
      wordAfter 0 (stagesWord (X.take (2 * j))) =
        cabledWidth (cableBase m) (levelWord [] T.layers j) := by
    intro j hj
    induction j with
    | zero => exact ⟨trivial, rfl⟩
    | succ j ih =>
      obtain ⟨h₁, h₂⟩ := ih (by omega)
      obtain ⟨s, hs⟩ := hX (2 * j) (by omega)
      obtain ⟨b, hb⟩ := hX (2 * j + 1) (by omega)
      have hlj := List.getElem?_eq_getElem (l := T.layers) (i := j) (by omega)
      obtain ⟨h₃, h₄⟩ := hJ j (by omega) s hs
      have h₅ := hB j _ b hlj hb
      obtain ⟨f, f'⟩ := fits_cabledPiece (cableBase m) T.layers[j].2.1
      have F := (f.move (cabledWidth (cableBase m) T.layers[j].1)).pad
        (cabledWidth (cableBase m) T.layers[j].2.2)
      have F' := (f.move (cabledWidth (cableBase m) T.layers[j].1)).wordAfter_pad
        (cabledWidth (cableBase m) T.layers[j].2.2)
      rw [f.wordAfter_move, f'] at F'
      have e : cabledWidth (cableBase m) (levelWord [] T.layers j) = cabledWidth (cableBase m)
          T.layers[j].1 + cabledWidth (cableBase m) (T.layers[j].2.1.dom TangleStrand.reverse
            PEmpty.elim) + cabledWidth (cableBase m) T.layers[j].2.2 := by
        rw [(levelWord_eq T.isPath).1 j _ hlj, Layer.dom, cabledWidth_append, cabledWidth_append]
      have hw : wordAfter 0 (stagesWord (X.take (2 * j)) ++ s.word) = cabledWidth (cableBase m)
          T.layers[j].1 + cabledWidth (cableBase m) (T.layers[j].2.1.dom TangleStrand.reverse
            PEmpty.elim) + cabledWidth (cableBase m) T.layers[j].2.2 := by
        rw [wordAfter_append, h₂, h₄, e]
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, stagesWord_take_succ hb,
        stagesWord_take_succ hs, h₅]
      refine ⟨fits_append.2 ⟨fits_append.2 ⟨h₁, h₂.symm ▸ h₃⟩, hw.symm ▸ F⟩, ?_⟩
      rw [wordAfter_append, hw]
      refine F'.trans ?_
      rw [levelWord, hlj, Option.elim_some, Layer.cod, cabledWidth_append, cabledWidth_append]
  refine ⟨?_, fun j l hj => ?_, fun j hj => ⟨hX _ (by omega), (key j hj).2⟩⟩
  · obtain ⟨h₁, h₂⟩ := key _ le_rfl
    obtain ⟨s, hs⟩ := hX (2 * T.layers.length) (by omega)
    rw [← List.take_of_length_le hl.le, stagesWord_take_succ hs, fits_append, h₂]
    exact ⟨h₁, (hJ _ le_rfl s hs).1⟩
  · obtain ⟨s, hs⟩ := hX (2 * j + 1) (by have := (List.getElem?_eq_some_iff.1 hj).1; omega)
    exact ⟨s, hs, hB j l s hj hs⟩

/-- The empty lists between the lists `f x`, and these. -/
theorem getElem?_levels {α β : Type} (f : α → List β) : ∀ (D : List α) (j : ℕ),
    (((D.flatMap fun x => [[], f x]) ++ [[]])[2 * j]? = if j ≤ D.length then some [] else none) ∧
      ((D.flatMap fun x => [[], f x]) ++ [[]])[2 * j + 1]? = (D[j]?).map f
  | [], 0 => by simp
  | [], j + 1 => by simp
  | x :: D, 0 => by simp
  | x :: D, j + 1 => by
    have ih := getElem?_levels f D j
    simp only [List.flatMap_cons, List.append_assoc, List.length_cons, add_le_add_iff_right,
      show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    exact ih

variable (M : TangleMarking T) (t : Fin r → ℤ) (ν : Option (ℤ → ℤ × ℤ))

/-- The words of the stages of a cable. -/
theorem TangleMarking.word_colourTower (m : Fin r → ℕ) {j : ℕ} {s : TowerStage} :
    ((M.colourTower t m ν)[2 * j]? = some s → s.word = []) ∧
      ∀ l, T.layers[j]? = some l → (M.colourTower t m ν)[2 * j + 1]? = some s →
        s.word = layerBlock (cableBase m) l := by
  have h := getElem?_levels (List.map PlanarPiece.ofLayer)
    (cabledLayers T.layers (segmentBase T.layers m)) j
  rw [← M.map_word_colourTower t m ν, ← List.getElem?_map, map_ofLayer_cabledLayers] at h
  simp only [List.getElem?_map] at h
  refine ⟨fun hs => ?_, fun l hl hs => ?_⟩
  · rw [hs] at h
    have := h.1
    split_ifs at this <;> simp_all
  · rw [hs, hl] at h
    exact Option.some_injective _ h.2

/-- **The tower of a cable.** -/
theorem TangleMarking.isCableTower_colourTower (m : Fin r → ℕ) :
    IsCableTower T m (M.colourTower t m ν) :=
  isCableTower_of_words (M.length_addShifts _ _ (by simp) _)
    (fun j _ s hs => by
      rw [(M.word_colourTower t ν m).1 hs]
      exact ⟨trivial, rfl⟩)
    fun j l s hl hs => (M.word_colourTower t ν m).2 l hl hs

variable {i : Fin r} {a : ℕ} (δ : ℤ)

/-- The words of the stages of the last tower of a movie. -/
theorem TangleMarking.map_word_movieTower (hm : m' = Function.update m i (m i + 2)) :
    (M.movieTower t m i a δ (M.path i).length ν).map TowerStage.word =
      ((M.colourTower t m' ν).map TowerStage.word).set (2 * (M.point i).1)
        [.cap (markedPlace M m' i a (m i)), .cup (markedPlace M m' i a (m i))] := by
  obtain rfl : m' = addTwo m i := hm
  obtain ⟨pre, post, h, q, hl, -, e, e'⟩ :=
    exists_gap_cut M t m i a δ (p := (M.path i).length) le_rfl
  have K := (M.isHeadShift_movieTower none ν t (m := m) rfl i a δ (M.path i).length).2
  have K' : (M.movieTower t m i a δ (M.path i).length ν).map TowerStage.word =
      (M.movieTower t m i a δ (M.path i).length).map TowerStage.word := by
    rw [K]
    cases M.movieTower t m i a δ (M.path i).length <;> rfl
  rw [K', M.map_word_colourTower t _ ν, ← M.map_word_colourTower t _ none, e, e', ← hl]
  simp [TowerStage.word]

/-- **The tower of a cable with a turn.** -/
theorem TangleMarking.isCableTower_movieTower (ha : a ≤ m i)
    (hm : m' = Function.update m i (m i + 2)) :
    IsCableTower T m' (M.movieTower t m i a δ (M.path i).length ν) := by
  have e := M.map_word_movieTower t ν (a := a) δ hm
  have he : ∀ n, ((M.movieTower t m i a δ (M.path i).length ν)[n]?).map TowerStage.word = _ :=
    fun n => (List.getElem?_map ..).symm.trans (congrArg (·[n]?) e)
  simp only [List.getElem?_set, List.getElem?_map] at he
  refine isCableTower_of_words (M.length_addShifts _ _ (by simp) _) (fun j hj s hs => ?_)
    fun j l s hl hs => ?_
  · have h := he (2 * j)
    rw [hs] at h
    have hp := markedPlace_add_le M m' i (n := m i) (c := 2) ha (by simp [hm])
    split_ifs at h with h₁ h₂
    · obtain rfl : (M.point i).1 = j := by omega
      rw [Option.some_injective _ h]
      change _ ≤ cabledWidth (cableBase m') _ at hp
      simp only [Fits, wordAfter, PlanarPiece.place, PlanarPiece.ins, PlanarPiece.after, and_true]
      omega
    · simp at h
    · obtain ⟨s', hs', hw⟩ := Option.map_eq_some_iff.1 h.symm
      rw [← hw, (M.word_colourTower t ν m').1 hs']
      exact ⟨trivial, rfl⟩
  · have h := he (2 * j + 1)
    rw [hs, if_neg (by omega)] at h
    obtain ⟨s', hs', hw⟩ := Option.map_eq_some_iff.1 h.symm
    rw [← hw]
    exact (M.word_colourTower t ν m').2 l hl hs'

/-- The crossing of two parallels is the piece of the word with this number. -/
theorem IsCableTower.getElem?_crossing (hX : IsCableTower T m X) {j : ℕ}
    {pw qw : List (TangleStrand r)} {x y : TangleStrand r} {o : Bool}
    (hl : T.layers[j]? = some (pw, .inr (.inr (.inr (x, y, o))), qw)) {U V : ℕ}
    (hU : U < cableBase m x.1) (hV : V < cableBase m y.1) :
    (∃ s, X[2 * j + 1]? = some s ∧
      (cableBase m x.1 - 1 - U) * cableBase m y.1 + V < s.word.length) ∧
    (stagesWord X)[(cableBase m x.1 - 1 - U) * cableBase m y.1 + V + stageOffset X (2 * j + 1)]? =
      some (.cross (cabledWidth (cableBase m) pw + (U + V)) o) := by
  obtain ⟨s, hs, hw⟩ := hX.layer j _ hl
  have h : s.word[(cableBase m x.1 - 1 - U) * cableBase m y.1 + V]? =
      some (.cross (cabledWidth (cableBase m) pw + (U + V)) o) := by
    rw [hw, layerBlock, cabledPiece, List.getElem?_map, getElem?_grid o hU hV]
    rfl
  have hlt := (List.getElem?_eq_some_iff.1 h).1
  exact ⟨⟨s, hs, hlt⟩, (getElem?_stagesWord hs hlt).trans h⟩

end FoamCat
