/-
Straight labels of the cable of a framed link, with or without a turnback.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.ComponentLabels
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.LaneRuns
import Mathlib.Data.List.SplitLengths

/-!
# Straight labels of cables

In the word of a cable of a framed link two neighbouring parallels may turn back at the marked point
of their component.  Straight labels of this word depend on the parallel alone, and they are equal
on the two parallels that turn back.

## Main definitions

* `FoamCat.turnedBlocks`: the cables of the layers, with a word at one level.
* `FoamCat.parallelNames`: names of the parallels of a strand.
* `FoamCat.IsTurnedName`: the names when two parallels turn back.

## Main results

* `FoamCat.eq_of_parallelName`: straight labels with the same name are equal.
-/

open Diagram.Layered

namespace FoamCat

open PlanarPiece

/-- **Straight labels at two parallels that turn back.**  Only the labels of their strand change,
and the two have the same label. -/
theorem Labels.turn {β : Type*} {X Y : List (List β)} {s u : ℕ} {E : List β}
    (h : Labels IsStraight [.cap (((X.take s).map List.length).sum + u),
      .cup (((X.take s).map List.length).sum + u)] X.flatten Y.flatten)
    (hXY : X.map List.length = Y.map List.length) (hE : X[s]? = some E) (hu : u + 2 ≤ E.length) :
    (∀ s', s' ≠ s → X[s']? = Y[s']?) ∧ E[u]? = E[u + 1]? := by
  obtain ⟨P, Q, rfl, rfl⟩ : ∃ P Q, X = P ++ E :: Q ∧ P.length = s := by
    obtain ⟨hs, rfl⟩ := List.getElem?_eq_some_iff.1 hE
    exact ⟨X.take s, X.drop (s + 1), by rw [← List.drop_eq_getElem_cons, List.take_append_drop],
      by simp [hs.le]⟩
  obtain ⟨E₁, E₂, a, b, rfl, rfl⟩ : ∃ E₁ E₂ a b, E = E₁ ++ a :: b :: E₂ ∧ E₁.length = u :=
    ⟨E.take u, E.drop (u + 1 + 1), E[u], E[u + 1], by
      rw [← List.drop_eq_getElem_cons, ← List.drop_eq_getElem_cons, List.take_append_drop],
      by simp; omega⟩
  rw [List.take_left, ← List.length_flatten] at h
  obtain ⟨Z, ⟨U, V, e, hU, hX, rfl⟩, h⟩ := labels_cons.1 h
  obtain ⟨U', V', e', hU', hZ, hY⟩ := labels_singleton.1 h
  obtain ⟨rfl, rfl⟩ := List.append_inj hZ (hU.trans hU'.symm)
  have hX' : (P.flatten ++ E₁) ++ a :: b :: (E₂ ++ Q.flatten) = U ++ e :: e :: V := by
    simpa using hX
  obtain ⟨rfl, hV⟩ := List.append_inj hX' (by simp [hU])
  obtain ⟨rfl, rfl, rfl⟩ : a = e ∧ b = e ∧ E₂ ++ Q.flatten = V := by simpa using hV
  obtain rfl : Y = P ++ (E₁ ++ e' :: e' :: E₂) :: Q :=
    eq_of_flatten_eq (by simp [hY]) (by simp [← hXY])
  refine ⟨fun s' hs' => ?_, by simp⟩
  simp only [List.getElem?_append, List.getElem?_cons]
  split_ifs <;> first | rfl | omega

variable {r : ℕ} (T : FramedTangle r [] []) (m : Fin r → ℕ)

/-- The cables of the layers, with the word `J` at the level `j₀`. -/
def turnedBlocks (j₀ : ℕ) (J : List PlanarPiece) : List (List PlanarPiece) :=
  (T.layers.map (layerBlock (cableBase m))).insertIdx j₀ J

/-- The number of the block above the level `j`, when there is one more at the level `j₀`; for
`j₀ + 1` instead of `j₀` it is the number of blocks below the level. -/
def blockNumber (j₀ j : ℕ) : ℕ := if j < j₀ then j else j + 1

theorem blockNumber_succ (j₀ j : ℕ) : blockNumber (j₀ + 1) (j + 1) = blockNumber j₀ j + 1 := by
  simp only [blockNumber, Nat.add_lt_add_iff_right]
  split_ifs <;> rfl

/-- The levels of a word with one more block. -/
theorem blockLevel_insertIdx (w : List PlanarPiece) : ∀ {B : List (List PlanarPiece)} {n : ℕ}
    (j : ℕ), n ≤ B.length → blockLevel (B.insertIdx n w) (blockNumber n j) =
      blockLevel B j + if j < n then 0 else w.length
  | B, 0, j, _ => by simp [blockNumber, blockLevel_cons, Nat.add_comm]
  | b :: B, n + 1, 0, _ => by simp [blockNumber, blockLevel]
  | b :: B, n + 1, j + 1, h => by
    rw [List.insertIdx_succ_cons, blockNumber_succ, blockLevel_cons, blockLevel_cons,
      blockLevel_insertIdx w j (Nat.le_of_succ_le_succ h), Nat.add_assoc]
    simp only [Nat.add_lt_add_iff_right]

/-- The word with one more block. -/
theorem flatten_insertIdx (w : List PlanarPiece) : ∀ {B : List (List PlanarPiece)} {n : ℕ},
    n ≤ B.length → (B.insertIdx n w).flatten =
      B.flatten.take (blockLevel B n) ++ w ++ B.flatten.drop (blockLevel B n)
  | B, 0, _ => by simp [blockLevel]
  | b :: B, n + 1, h => by
    rw [List.insertIdx_succ_cons, List.flatten_cons, flatten_insertIdx w (Nat.le_of_succ_le_succ h),
      blockLevel_cons]
    simp [List.take_append, List.drop_append, List.take_of_length_le]

variable {T m} {j₀ : ℕ} {J : List PlanarPiece}

theorem getElem?_turnedBlocks {j : ℕ} {l : TangleLayer r} (h : T.layers[j]? = some l) :
    (turnedBlocks T m j₀ J)[blockNumber j₀ j]? = some (layerBlock (cableBase m) l) := by
  rw [turnedBlocks, List.getElem?_insertIdx, blockNumber]
  split_ifs with h₁ h₂ h₃ <;> first | omega | simp [h]

theorem getElem?_turnedBlocks_self (hj₀ : j₀ ≤ T.layers.length) :
    (turnedBlocks T m j₀ J)[j₀]? = some J := by
  simp [turnedBlocks, List.getElem?_insertIdx, hj₀]

/-- The blocks are the cables of the layers and the further word. -/
theorem cases_turnedBlocks {n : ℕ} {b : List PlanarPiece}
    (h : (turnedBlocks T m j₀ J)[n]? = some b) :
    (n = j₀ ∧ b = J) ∨ ∃ j l, T.layers[j]? = some l ∧ n = blockNumber j₀ j ∧
      b = layerBlock (cableBase m) l := by
  rw [turnedBlocks, List.getElem?_insertIdx] at h
  split_ifs at h with h₁ h₂ h₃
  · obtain ⟨l, hl, e⟩ := Option.map_eq_some_iff.1 (List.getElem?_map .. ▸ h)
    exact Or.inr ⟨n, l, hl, by simp [blockNumber, h₁], e.symm⟩
  · exact Or.inl ⟨h₂, (Option.some_injective _ h).symm⟩
  · obtain ⟨l, hl, e⟩ := Option.map_eq_some_iff.1 (List.getElem?_map .. ▸ h)
    exact Or.inr ⟨n - 1, l, hl, by rw [blockNumber, if_neg (by omega)]; omega, e.symm⟩

variable (m) in
/-- Names of the parallels of a strand: the component and a number that `f` gives to the number of
the parallel along its strand. -/
def parallelNames (f : Fin r → ℕ → ℕ) (y : TangleStrand r) : List (Fin r × ℕ) :=
  y.1.elim [] fun i => (List.range (m i)).map fun a => (i, f i (laneIndex (m i) y.2 a))

variable (T m) in
/-- The word `J` at the level `j₀` is empty, and `f` is the identity, or two parallels turn back at
the marked point of their component, and `f` gives them the same number. -/
def IsTurnedName (M : TangleMarking T) (j₀ : ℕ) (J : List PlanarPiece) (f : Fin r → ℕ → ℕ) : Prop :=
  J = [] ∧ (∀ i a, f i a = a) ∨ ∃ (i₀ : Fin r) (g : ℕ) (up : Bool), g + 1 < m i₀ ∧
    (M.point i₀).1 = j₀ ∧
    (levelWord [] T.layers j₀)[(M.point i₀).2]? = some (some i₀, up) ∧
    (∀ i a, f i a = if i = i₀ ∧ a = g + 1 then g else a) ∧
    let p := (((levelWord [] T.layers j₀).take (M.point i₀).2).map fun y => cableBase m y.1).sum +
      if up then g else m i₀ - 2 - g
    J = [.cap p, .cup p]

/-- All straight labels are found below and above the layers. -/
theorem exists_mem_layerLevel {β : Type*} (hj₀ : j₀ ≤ T.layers.length)
    (hJ : J = [] ∨ ∃ p, J = [.cap p, .cup p]) {Λ : ℕ → List β}
    (hΛ : IsLabelled IsStraight (turnedBlocks T m j₀ J).flatten Λ) {l : ℕ} {x : β}
    (hl : l ≤ (turnedBlocks T m j₀ J).flatten.length) (hx : x ∈ Λ l) :
    ∃ j ≤ T.layers.length, ∃ n, (n = blockNumber j₀ j ∨ n = blockNumber (j₀ + 1) j) ∧
      x ∈ Λ (blockLevel (turnedBlocks T m j₀ J) n) := by
  have hB : turnedBlocks T m j₀ J ≠ [] := fun h => by
    have := getElem?_turnedBlocks_self (m := m) (J := J) hj₀
    simp [h] at this
  obtain ⟨n, b, k, hb, hk, rfl⟩ := exists_blockLevel hB hl
  have h := hΛ.block hb
  have hn := blockLevel_succ hb
  rcases cases_turnedBlocks hb with ⟨rfl, rfl⟩ | ⟨j, l, hj, rfl, rfl⟩
  · have h₀ : x ∈ Λ (blockLevel (turnedBlocks T m n b) n) → ∃ j ≤ T.layers.length, ∃ n',
        (n' = blockNumber n j ∨ n' = blockNumber (n + 1) j) ∧
          x ∈ Λ (blockLevel (turnedBlocks T m n b) n') := fun h =>
      ⟨n, hj₀, n, Or.inr (by simp [blockNumber]), h⟩
    rcases hJ with rfl | ⟨p, rfl⟩
    · obtain rfl : k = 0 := by simpa using hk
      exact h₀ hx
    · rcases k with _ | _ | _ | k
      · exact h₀ hx
      · exact h₀ ((h 0 _ rfl).subset.1 (by simp) hx)
      · exact ⟨n, hj₀, n + 1, Or.inl (by simp [blockNumber]), by rwa [hn]⟩
      · simp at hk
  · have hj' := (List.getElem?_eq_some_iff.1 hj).1
    rcases layerBlock_turns (cableBase m) l with h' | h'
    · exact ⟨j, hj'.le, _, Or.inl rfl, h.subset.1 h' k hk hx⟩
    · exact ⟨j + 1, hj', _, Or.inr (blockNumber_succ j₀ j).symm, hn ▸ h.subset.2 h' k hk hx⟩

/-- **Straight labels with the same name are equal.** -/
theorem eq_of_parallelName {β : Type*} (M : TangleMarking T) (hj₀ : j₀ ≤ T.layers.length)
    {f : Fin r → ℕ → ℕ} (hJ : IsTurnedName T m M j₀ J f) {Λ : ℕ → List (β × Fin r × ℕ)}
    (hΛ : IsLabelled IsStraight (turnedBlocks T m j₀ J).flatten Λ)
    (hname : ∀ j ≤ T.layers.length, ∀ n, n = blockNumber j₀ j ∨ n = blockNumber (j₀ + 1) j →
      (Λ (blockLevel (turnedBlocks T m j₀ J) n)).map Prod.snd =
        (levelWord [] T.layers j).flatMap (parallelNames m f))
    {l l' : ℕ} {x x' : β × Fin r × ℕ} (hl : l ≤ (turnedBlocks T m j₀ J).flatten.length)
    (hl' : l' ≤ (turnedBlocks T m j₀ J).flatten.length) (hx : x ∈ Λ l) (hx' : x' ∈ Λ l')
    (h : x.2 = x'.2) : x = x' := by
  -- the labels strand by strand
  let t (n j : ℕ) : List (List (β × Fin r × ℕ)) :=
    ((levelWord [] T.layers j).map fun y => cableBase m y.1).splitLengths
      (Λ (blockLevel (turnedBlocks T m j₀ J) n))
  have hlen : ∀ j, ∀ y ∈ levelWord [] T.layers j, (parallelNames m f y).length = cableBase m y.1 :=
    fun j y hy => by
      obtain ⟨s, hs⟩ := List.mem_iff_getElem?.1 hy
      obtain ⟨i, hi⟩ := exists_name_of_strand hs
      simp [parallelNames, hi, cableBase]
  have ht : ∀ j ≤ T.layers.length, ∀ n, n = blockNumber j₀ j ∨ n = blockNumber (j₀ + 1) j →
      (t n j).flatten = Λ (blockLevel (turnedBlocks T m j₀ J) n) ∧
        (t n j).map List.length = (levelWord [] T.layers j).map (fun y => cableBase m y.1) ∧
        (t n j).map (List.map Prod.snd) = (levelWord [] T.layers j).map (parallelNames m f) := by
    intro j hj n hn
    have h := congrArg List.length (hname j hj n hn)
    rw [List.length_map, List.length_flatMap, List.map_congr_left (hlen j)] at h
    have h₁ : (t n j).flatten = _ := List.flatten_splitLengths _ _ h.le
    have h₂ : (t n j).map List.length = _ := List.map_splitLengths_length _ _ h.ge
    refine ⟨h₁, h₂, eq_of_flatten_eq ?_ ?_⟩
    · rw [← List.map_flatten, h₁, hname j hj n hn, List.flatMap_def]
    · simp only [List.map_map, Function.comp_def, List.length_map, List.map_congr_left (hlen j)]
      exact h₂
  have hrun : ∀ j l, T.layers[j]? = some l →
      LayerRuns l (t (blockNumber j₀ j) j) (t (blockNumber (j₀ + 1) (j + 1)) (j + 1)) := by
    intro j l hj
    have hj' := (List.getElem?_eq_some_iff.1 hj).1
    obtain ⟨h₁, h₂, -⟩ := ht j hj'.le _ (Or.inl rfl)
    obtain ⟨h₃, h₄, -⟩ := ht (j + 1) hj' _ (Or.inr rfl)
    have hb := getElem?_turnedBlocks (m := m) (j₀ := j₀) (J := J) hj
    refine Labels.layerRuns (μ := cableBase m) ?_ (by rw [h₂, (levelWord_eq T.isPath).1 _ _ hj])
      (by rw [h₄, levelWord, hj, Option.elim_some])
    rw [h₁, h₃, blockNumber_succ, blockLevel_succ hb]
    exact ⟨_, rfl, rfl, hΛ.block hb⟩
  have hturn : Labels IsStraight J (t j₀ j₀).flatten (t (j₀ + 1) j₀).flatten := by
    have hb := getElem?_turnedBlocks_self (m := m) (J := J) hj₀
    rw [(ht j₀ hj₀ _ (Or.inr (by simp [blockNumber]))).1,
      (ht j₀ hj₀ _ (Or.inl (by simp [blockNumber]))).1, blockLevel_succ hb]
    exact ⟨_, rfl, rfl, hΛ.block hb⟩
  -- the labels do not change at the points that are not marked, and two are equal at a turnback
  have hcut : (∀ s, (∀ i, M.point i ≠ (j₀, s)) → (t j₀ j₀)[s]? = (t (j₀ + 1) j₀)[s]?) ∧
      ((∀ i a, f i a = a) ∨ ∃ (i₀ : Fin r) (g s : ℕ) (up : Bool) (E : List (β × Fin r × ℕ)),
        g + 1 < m i₀ ∧ (levelWord [] T.layers j₀)[s]? = some (some i₀, up) ∧
        (∀ i a, f i a = if i = i₀ ∧ a = g + 1 then g else a) ∧ (t j₀ j₀)[s]? = some E ∧
        E[laneIndex (m i₀) up g]? = E[laneIndex (m i₀) up (g + 1)]?) := by
    rcases hJ with ⟨rfl, hf⟩ | ⟨i₀, g, up, hg, rfl, hs, hf, rfl⟩
    · have h₁ := (ht j₀ hj₀ j₀ (Or.inr (by simp [blockNumber]))).2.1
      have h₂ := (ht j₀ hj₀ (j₀ + 1) (Or.inl (by simp [blockNumber]))).2.1
      exact ⟨fun s _ => by rw [eq_of_flatten_eq (labels_nil.1 hturn) (h₁.trans h₂.symm)],
        Or.inl hf⟩
    · obtain ⟨-, h₁, -⟩ := ht _ hj₀ _ (Or.inr (by simp [blockNumber]; rfl))
      obtain ⟨-, h₂, -⟩ := ht _ hj₀ _ (Or.inl (by simp [blockNumber]; rfl))
      obtain ⟨E, hE, hE'⟩ : ∃ E, (t (M.point i₀).1 (M.point i₀).1)[(M.point i₀).2]? = some E ∧
          E.length = m i₀ := by
        have h := congrArg (·[(M.point i₀).2]?) h₁
        simp only [List.getElem?_map, hs, Option.map_some, Option.map_eq_some_iff] at h
        exact h
      rw [List.map_take, ← h₁, ← List.map_take] at hturn
      obtain ⟨h, h'⟩ := Labels.turn hturn (h₁.trans h₂.symm) hE (by split_ifs <;> omega)
      refine ⟨fun s hs => h s fun e => hs i₀ (by rw [e]),
        Or.inr ⟨i₀, g, _, up, E, hg, hs, hf, hE, ?_⟩⟩
      cases up
      · simp only [laneIndex, Bool.false_eq_true, if_false] at h' ⊢
        rw [show m i₀ - 1 - g = m i₀ - 2 - g + 1 by omega,
          show m i₀ - 1 - (g + 1) = m i₀ - 2 - g by omega, h']
      · exact h'
  obtain ⟨K, hK⟩ := exists_componentLabels M (below := fun j => t (blockNumber (j₀ + 1) j) j)
    (above := fun j => t (blockNumber j₀ j) j) hrun fun j s hs => by
      rcases eq_or_ne j j₀ with rfl | hj
      · simpa [blockNumber] using hcut.1 s hs
      · rw [show blockNumber (j₀ + 1) j = blockNumber j₀ j by
          simp only [blockNumber]; split_ifs <;> omega]
  have hlane : ∀ (i : Fin r) (up : Bool) (X : List (β × Fin r × ℕ)) (a : ℕ), X.length = m i →
      a < m i → (if up then X else X.reverse)[a]? = X[laneIndex (m i) up a]? := by
    rintro i (_ | _) X a hX ha
    · simp [laneIndex, List.getElem?_reverse (hX ▸ ha), hX]
    · rfl
  have key : ∀ l x, l ≤ (turnedBlocks T m j₀ J).flatten.length → x ∈ Λ l →
      ∃ i X a, K i = some X ∧ X[a]? = some x ∧ x.2 = (i, f i a) := by
    intro l x hl hx
    obtain ⟨j, hj, n, hn, hx⟩ := exists_mem_layerLevel hj₀
      (hJ.imp And.left fun ⟨i₀, g, up, _, _, _, _, h⟩ => ⟨_, h⟩) hΛ hl hx
    obtain ⟨h₁, -, h₃⟩ := ht j hj n hn
    obtain ⟨E, hE, hx⟩ := List.mem_flatten.1 (h₁ ▸ hx)
    obtain ⟨s, hs⟩ := List.mem_iff_getElem?.1 hE
    obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 hx
    have h := congrArg (·[s]?) h₃
    simp only [List.getElem?_map, hs, Option.map_some] at h
    obtain ⟨⟨y, up⟩, hy, hE'⟩ := Option.map_eq_some_iff.1 h.symm
    obtain ⟨i, rfl⟩ : ∃ i, y = some i := exists_name_of_strand hy
    obtain ⟨X, hX, rfl⟩ : ∃ X, K i = some X ∧ (if up then X else X.reverse) = E := by
      rw [← Option.map_eq_some_iff, ← hs]
      rcases hn with rfl | rfl
      · exact (hK j s i up hy).2.symm
      · exact (hK j s i up hy).1.symm
    have hlen : X.length = m i := by
      simpa [parallelNames, apply_ite, eq_comm] using congrArg List.length hE'
    have hbm : b < m i := by
      simpa [apply_ite, hlen] using (List.getElem?_eq_some_iff.1 hb).1
    refine ⟨i, X, laneIndex (m i) up b, hX, by rw [← hlane i up X b hlen hbm, hb], ?_⟩
    have h := congrArg (·[b]?) hE'
    simpa [parallelNames, hb, hbm, eq_comm] using h
  obtain ⟨i, X, a, hX, ha, e⟩ := key l x hl hx
  obtain ⟨i', X', a', hX', ha', e'⟩ := key l' x' hl' hx'
  rw [e, e', Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  obtain rfl := Option.some_injective _ (hX.symm.trans hX')
  suffices X[a]? = X[a']? from Option.some_injective _ (ha.symm.trans (this.trans ha'))
  rcases hcut.2 with hf | ⟨i₀, g, s, up, E, hg, hs, hf, hE, hE'⟩
  · rw [← hf i a, ← hf i a', h]
  · obtain ⟨Y, hY, rfl⟩ := Option.map_eq_some_iff.1
      ((by simpa [blockNumber] using (hK j₀ s i₀ up hs).1.symm :
        ((K i₀).map fun X => if up then X else X.reverse) = (t j₀ j₀)[s]?).trans hE)
    have hlen : Y.length = m i₀ := by
      have h := congrArg (·[s]?) (ht j₀ hj₀ j₀ (Or.inr (by simp [blockNumber]))).2.1
      simpa [hE, hs, cableBase, apply_ite] using h
    rw [hlane _ _ _ _ hlen (laneIndex_lt _ (by omega)), laneIndex_laneIndex _ (by omega),
      hlane _ _ _ _ hlen (laneIndex_lt _ hg), laneIndex_laneIndex _ hg] at hE'
    rw [hf, hf] at h
    split_ifs at h with h₁ h₂ h₂
    · rw [h₁.2, h₂.2]
    · obtain ⟨rfl, rfl⟩ := h₁
      obtain rfl := Option.some_injective _ (hX.symm.trans hY)
      rw [← h, hE']
    · obtain ⟨rfl, rfl⟩ := h₂
      obtain rfl := Option.some_injective _ (hX.symm.trans hY)
      rw [h, hE']
    · rw [h]

end FoamCat
