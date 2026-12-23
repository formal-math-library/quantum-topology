/-
Labels on the places of planar words.
-/
import Canon.Lemmas.FoamCategories.Kirby.CabledMoves

/-!
# Labelled words

The strands between the pieces of a planar word carry labels.  A strand keeps its label at cups and
caps, and the labels at the four corners of a crossing satisfy a given condition.  In a straight
labelling the two strands of a crossing keep their labels as well.

## Main definitions

* `FoamCat.PieceLabels`: labels below and above a piece.
* `FoamCat.IsLabelled`: labels at all levels of a word.
* `FoamCat.Labels`: labels below and above a word that extend to all levels between.

## Main results

* `FoamCat.labels_nestedCups`, `FoamCat.labels_nestedCaps`, `FoamCat.labels_grid`: labels of cabled
  pieces.
* `FoamCat.Labels.exists_of_nestedCups`, `FoamCat.Labels.exists_of_nestedCaps`,
  `FoamCat.Labels.eq_of_grid`: the ends of straight labellings of cabled pieces.
-/

namespace FoamCat

open PlanarPiece

variable {β : Type*}

/-- **Labels on the strands of a piece**: `X` lists those below and `Y` those above it, from the
left to the right.  The labels at the corners of a crossing satisfy `cr`, anticlockwise from the
lower left one on. -/
def PieceLabels (cr : Bool → (Fin 4 → β) → Prop) : PlanarPiece → List β → List β → Prop
  | .cup i, X, Y => ∃ U V e, U.length = i ∧ X = U ++ V ∧ Y = U ++ e :: e :: V
  | .cap i, X, Y => ∃ U V e, U.length = i ∧ X = U ++ e :: e :: V ∧ Y = U ++ V
  | .cross i o, X, Y => ∃ U V e, U.length = i ∧ X = U ++ e 0 :: e 1 :: V ∧
      Y = U ++ e 3 :: e 2 :: V ∧ cr o e

/-- **Labels of a word**: the list `L l` labels the strands at the level `l`. -/
def IsLabelled (cr : ℕ → Bool → (Fin 4 → β) → Prop) (w : List PlanarPiece) (L : ℕ → List β) :
    Prop :=
  ∀ l p, w[l]? = some p → PieceLabels (cr l) p (L l) (L (l + 1))

/-- The labels `X` below a word and `Y` above it are those of a labelling. -/
def Labels (cr : ℕ → Bool → (Fin 4 → β) → Prop) (w : List PlanarPiece) (X Y : List β) : Prop :=
  ∃ L, L 0 = X ∧ L w.length = Y ∧ IsLabelled cr w L

variable {cr : ℕ → Bool → (Fin 4 → β) → Prop} {v w : List PlanarPiece} {p : PlanarPiece}
  {L : ℕ → List β} {X Y Z : List β}

theorem isLabelled_append : IsLabelled cr (v ++ w) L ↔
    IsLabelled cr v L ∧ IsLabelled (fun l => cr (v.length + l)) w fun l => L (v.length + l) := by
  refine ⟨fun h => ⟨fun l p hp => h l p ?_, fun l p hp => h _ p ?_⟩, fun h l p hp => ?_⟩
  · rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hp).1]
  · rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  · rcases Nat.lt_or_ge l v.length with hl | hl
    · exact h.1 l p (by rwa [List.getElem?_append_left hl] at hp)
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hp
      exact h.2 l p hp

theorem labels_nil : Labels cr [] X Y ↔ X = Y :=
  ⟨fun ⟨_, h, h', _⟩ => h.symm.trans h', fun h => ⟨fun _ => X, rfl, h, fun _ _ h => by simp at h⟩⟩

/-- Labels of two words, one above the other. -/
theorem exists_isLabelled_append {L' : ℕ → List β} (h : IsLabelled cr v L)
    (h' : IsLabelled (fun l => cr (v.length + l)) w L') (e : L v.length = L' 0) :
    ∃ L₀, IsLabelled cr (v ++ w) L₀ ∧ (∀ l ≤ v.length, L₀ l = L l) ∧
      ∀ l, L₀ (v.length + l) = L' l := by
  let L₀ (l : ℕ) : List β := if l < v.length then L l else L' (l - v.length)
  have h₁ : ∀ l ≤ v.length, L₀ l = L l := fun l hl => by
    rcases hl.lt_or_eq with hl | rfl
    · exact if_pos hl
    · simp [L₀, e]
  have h₂ : ∀ l, L₀ (v.length + l) = L' l := fun l => by simp [L₀]
  refine ⟨L₀, isLabelled_append.2 ⟨fun l p hp => ?_, fun l p hp => ?_⟩, h₁, h₂⟩
  · have hl := (List.getElem?_eq_some_iff.1 hp).1
    rw [h₁ _ hl.le, h₁ _ hl]
    exact h l p hp
  · simpa only [h₂] using h' l p hp

theorem labels_append : Labels cr (v ++ w) X Z ↔
    ∃ Y, Labels cr v X Y ∧ Labels (fun l => cr (v.length + l)) w Y Z := by
  constructor
  · rintro ⟨L, rfl, rfl, h⟩
    obtain ⟨h₁, h₂⟩ := isLabelled_append.1 h
    exact ⟨L v.length, ⟨L, rfl, rfl, h₁⟩, _, rfl, by simp, h₂⟩
  · rintro ⟨Y, ⟨L, rfl, rfl, h₁⟩, L', hL, rfl, h₂⟩
    obtain ⟨L₀, h, h₁, h₂⟩ := exists_isLabelled_append h₁ h₂ hL.symm
    exact ⟨L₀, h₁ 0 (Nat.zero_le _), by rw [List.length_append, h₂], h⟩

theorem labels_singleton : Labels cr [p] X Y ↔ PieceLabels (cr 0) p X Y := by
  constructor
  · rintro ⟨L, rfl, rfl, h⟩
    exact h 0 p rfl
  · refine fun h => ⟨fun l => if l = 0 then X else Y, rfl, rfl, fun l q hq => ?_⟩
    obtain ⟨rfl, rfl⟩ : l = 0 ∧ p = q := by
      rcases l with _ | l <;> simp at hq
      exact ⟨rfl, hq⟩
    simpa using h

theorem labels_cons : Labels cr (p :: w) X Z ↔
    ∃ Y, PieceLabels (cr 0) p X Y ∧ Labels (fun l => cr (l + 1)) w Y Z := by
  rw [← List.singleton_append, labels_append]
  simp only [labels_singleton, List.length_singleton, Nat.add_comm 1]

/-! ### Words made of blocks -/

/-- The level below the block number `n` of a word. -/
def blockLevel (B : List (List PlanarPiece)) (n : ℕ) : ℕ := (B.take n).flatten.length

theorem blockLevel_succ {B : List (List PlanarPiece)} {n : ℕ} (h : B[n]? = some w) :
    blockLevel B (n + 1) = blockLevel B n + w.length := by
  rw [blockLevel, List.take_add_one, h, List.flatten_append, List.length_append]
  simp [blockLevel]

theorem blockLevel_cons (w : List PlanarPiece) (B : List (List PlanarPiece)) (n : ℕ) :
    blockLevel (w :: B) (n + 1) = w.length + blockLevel B n := by
  simp [blockLevel]

theorem blockLevel_mono (B : List (List PlanarPiece)) : Monotone (blockLevel B) := fun _ _ h =>
  (List.take_sublist_take_left h).flatten.length_le

theorem blockLevel_le (B : List (List PlanarPiece)) (n : ℕ) : blockLevel B n ≤ B.flatten.length :=
  (List.take_sublist n B).flatten.length_le

/-- The pieces of a block. -/
theorem getElem?_flatten_blockLevel {B : List (List PlanarPiece)} {n k : ℕ} (h : B[n]? = some w)
    (hk : k < w.length) : B.flatten[blockLevel B n + k]? = w[k]? := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have e : B.flatten = (B.take n).flatten ++ (B[n] ++ (B.drop (n + 1)).flatten) := by
    rw [← List.flatten_cons, ← List.drop_eq_getElem_cons, ← List.flatten_append,
      List.take_append_drop]
  rw [e, blockLevel, List.getElem?_append_right (by omega)]
  simp [List.getElem?_append_left hk]

/-- **Labels of blocks that fit together** are labels of the whole word. -/
theorem exists_isLabelled_flatten : ∀ (B : List (List PlanarPiece))
    (cr : ℕ → Bool → (Fin 4 → β) → Prop) (Y : ℕ → List β),
    (∀ n b, B[n]? = some b → Labels (fun l => cr (blockLevel B n + l)) b (Y n) (Y (n + 1))) →
    ∃ L, IsLabelled cr B.flatten L ∧ ∀ n ≤ B.length, L (blockLevel B n) = Y n
  | [], _, Y, _ => ⟨fun _ => Y 0, fun _ _ h => by simp at h, fun n hn => by
      rw [Nat.le_zero.1 hn]⟩
  | b :: B, cr, Y, h => by
    obtain ⟨L, hL₀, hL₁, hL⟩ := h 0 b rfl
    obtain ⟨L', hL', hY⟩ := exists_isLabelled_flatten B (fun l => cr (b.length + l))
      (fun n => Y (n + 1)) fun n b' hb => by
        have := h (n + 1) b' hb
        simpa only [blockLevel_cons, Nat.add_assoc] using this
    have h₀ := hY 0 (Nat.zero_le _)
    obtain ⟨L₀, h, h₁, h₂⟩ := exists_isLabelled_append
      (by simpa [blockLevel] using hL) hL' (hL₁.trans h₀.symm)
    refine ⟨L₀, h, fun n hn => ?_⟩
    rcases n with _ | n
    · exact (h₁ 0 (Nat.zero_le _)).trans hL₀
    · rw [blockLevel_cons, h₂, hY n (by simpa using hn)]

/-- The labels of a block. -/
theorem IsLabelled.block {B : List (List PlanarPiece)} (h : IsLabelled cr B.flatten L) {n : ℕ}
    (hw : B[n]? = some w) :
    IsLabelled (fun l => cr (blockLevel B n + l)) w fun l => L (blockLevel B n + l) :=
  fun _ p hp => h _ p
    ((getElem?_flatten_blockLevel hw (List.getElem?_eq_some_iff.1 hp).1).trans hp)

/-- Each level of a word is one of a block. -/
theorem exists_blockLevel : ∀ {B : List (List PlanarPiece)} {l : ℕ}, B ≠ [] →
    l ≤ B.flatten.length → ∃ n b k, B[n]? = some b ∧ k ≤ b.length ∧ l = blockLevel B n + k
  | b :: B, l, _, h => by
    rcases Nat.lt_or_ge b.length l with hl | hl
    · obtain ⟨n, b', k, hb, hk, e⟩ := exists_blockLevel (B := B) (l := l - b.length)
        (by rintro rfl; simp at h; omega) (by simp at h ⊢; omega)
      exact ⟨n + 1, b', k, hb, hk, by rw [blockLevel_cons]; omega⟩
    · exact ⟨0, b, l, rfl, hl, by simp [blockLevel]⟩

/-! ### Labels of cabled pieces -/

theorem labels_nestedCups (cr : ℕ → Bool → (Fin 4 → β) → Prop) : ∀ X U V : List β,
    Labels cr ((nestedCups X.length).map (PlanarPiece.move U.length)) (U ++ V)
      (U ++ (X ++ (X.reverse ++ V)))
  | [], U, V => labels_nil.2 (by simp)
  | e :: X, U, V => by
    have h := labels_nestedCups (fun l => cr (l + 1)) X (U ++ [e]) (e :: V)
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.cons_append,
      List.nil_append] at h
    simp only [List.length_cons, nestedCups, List.map_cons, List.map_map, move_comp_move,
      List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, move_cup,
      Nat.add_zero]
    exact labels_cons.2 ⟨_, ⟨U, V, e, rfl, rfl, rfl⟩, h⟩

theorem labels_nestedCaps (cr : ℕ → Bool → (Fin 4 → β) → Prop) : ∀ X U V : List β,
    Labels cr ((nestedCaps X.length).map (PlanarPiece.move U.length))
      (U ++ (X.reverse ++ (X ++ V))) (U ++ V)
  | [], U, V => labels_nil.2 (by simp)
  | e :: X, U, V => by
    have h := labels_nestedCaps (fun l => cr (l + 1)) X U V
    rw [List.length_cons, nestedCaps_succ, List.map_cons]
    exact labels_cons.2 ⟨_, ⟨U ++ X.reverse, X ++ V, e, by simp, by simp, by simp⟩, h⟩

theorem labels_crossingRow (o : Bool) (V : List β) : ∀ (B : ℕ)
    (cr : ℕ → Bool → (Fin 4 → β) → Prop) (ξ η η' : ℕ → β) (U : List β),
    (∀ b < B, cr b o ![ξ b, η' b, ξ (b + 1), η b]) →
    Labels cr ((crossingRow o B).map (PlanarPiece.move U.length))
      (U ++ ξ 0 :: ((List.range B).map η' ++ V)) (U ++ ((List.range B).map η ++ ξ B :: V))
  | 0, _, _, _, _, _, _ => labels_nil.2 (by simp)
  | B + 1, cr, ξ, η, η', U, h => by
    have ih := labels_crossingRow o V B (fun l => cr (l + 1)) (fun b => ξ (b + 1))
      (fun b => η (b + 1)) (fun b => η' (b + 1)) (U ++ [η 0]) fun b hb => h (b + 1) (by omega)
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.cons_append,
      List.nil_append] at ih
    simp only [crossingRow, List.map_cons, List.map_map, move_comp_move, move_cross, Nat.add_zero]
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
      List.cons_append]
    exact labels_cons.2 ⟨_, ⟨U, _, _, rfl, rfl, rfl, h 0 (by omega)⟩, ih⟩

theorem length_crossingRow (o : Bool) : ∀ B, (crossingRow o B).length = B
  | 0 => rfl
  | B + 1 => by simp [crossingRow, length_crossingRow o B]

theorem length_grid (o : Bool) : ∀ A B, (grid o A B).length = A * B
  | 0, _ => by simp [grid]
  | A + 1, B => by simp [grid, length_grid o A B, length_crossingRow, Nat.succ_mul]

/-- **Labels of a grid**: the strand `a` has the label `ξ a b` before and `ξ a (b + 1)` after its
crossing with the strand `b`, which has the label `η b (a + 1)` before and `η b a` after it. -/
theorem labels_grid (o : Bool) (B : ℕ) (V : List β) : ∀ (A : ℕ)
    (cr : ℕ → Bool → (Fin 4 → β) → Prop) (ξ η : ℕ → ℕ → β) (U : List β),
    (∀ a < A, ∀ b < B, cr ((A - 1 - a) * B + b) o ![ξ a b, η b (a + 1), ξ a (b + 1), η b a]) →
    Labels cr ((grid o A B).map (PlanarPiece.move U.length))
      (U ++ ((List.range A).map (ξ · 0) ++ ((List.range B).map (η · A) ++ V)))
      (U ++ ((List.range B).map (η · 0) ++ ((List.range A).map (ξ · B) ++ V)))
  | 0, _, _, _, _, _ => labels_nil.2 (by simp)
  | A + 1, cr, ξ, η, U, h => by
    have ih := labels_grid o B V A cr (fun a => ξ (a + 1)) (fun b a => η b (a + 1))
      (U ++ [ξ 0 0]) fun a ha b hb => by
        have := h (a + 1) (by omega) b hb
        rwa [show A + 1 - 1 - (a + 1) = A - 1 - a by omega] at this
    have hr := labels_crossingRow o ((List.range A).map (fun a => ξ (a + 1) B) ++ V) B
      (fun l => cr (A * B + l)) (ξ 0) (η · 0) (η · 1) U fun b hb => by
        have := h 0 (by omega) b hb
        rwa [show A + 1 - 1 - 0 = A by omega] at this
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.cons_append,
      List.nil_append] at ih
    simp only [grid, List.map_append, List.map_map, move_comp_move]
    simp only [List.range_succ_eq_map (n := A), List.map_cons, List.map_map, Function.comp_def,
      List.cons_append]
    refine labels_append.2 ⟨_, ih, ?_⟩
    rw [List.length_map, length_grid]
    exact hr

/-! ### Straight labellings -/

/-- The two strands of a crossing keep their labels. -/
def IsStraight (_ : ℕ) (_ : Bool) (e : Fin 4 → β) : Prop := e 2 = e 0 ∧ e 3 = e 1

theorem PieceLabels.subset {l : ℕ} (h : PieceLabels (IsStraight l) p X Y) :
    ((∀ i, p ≠ .cup i) → Y ⊆ X) ∧ ((∀ i, p ≠ .cap i) → X ⊆ Y) := by
  rcases p with i | i | ⟨i, o⟩
  · obtain ⟨U, V, e, -, rfl, rfl⟩ := h
    exact ⟨fun h => absurd rfl (h i), fun _ => by simp; grind⟩
  · obtain ⟨U, V, e, -, rfl, rfl⟩ := h
    exact ⟨fun _ => by simp; grind, fun h => absurd rfl (h i)⟩
  · obtain ⟨U, V, e, -, rfl, rfl, h₁, h₂⟩ := h
    rw [h₁, h₂]
    exact ⟨fun _ => by intro x; simp; grind, fun _ => by intro x; simp; grind⟩

/-- Without cups all labels of a word are below it, without caps they are above it. -/
theorem IsLabelled.subset (h : IsLabelled IsStraight w L) :
    ((∀ p ∈ w, ∀ i, p ≠ .cup i) → ∀ l ≤ w.length, L l ⊆ L 0) ∧
      ((∀ p ∈ w, ∀ i, p ≠ .cap i) → ∀ l ≤ w.length, L l ⊆ L w.length) := by
  refine ⟨fun hw l => ?_, fun hw l hl => ?_⟩
  · induction l with
    | zero => exact fun _ => List.Subset.refl _
    | succ l ih =>
      intro hl
      exact List.Subset.trans ((h l _ (List.getElem?_eq_getElem hl)).subset.1
        (hw _ (List.getElem_mem hl))) (ih (by omega))
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hl
    induction d generalizing l with
    | zero => rw [hd]; exact List.Subset.refl _
    | succ d ih =>
      exact List.Subset.trans ((h l _ (List.getElem?_eq_getElem (by omega))).subset.2
        (hw _ (List.getElem_mem _))) (ih (l + 1) (by omega) (by omega))

theorem Labels.exists_of_nestedCups : ∀ {n : ℕ} {U V Y : List β},
    Labels IsStraight ((nestedCups n).map (PlanarPiece.move U.length)) (U ++ V) Y →
    ∃ Z, Z.length = n ∧ Y = U ++ (Z ++ (Z.reverse ++ V))
  | 0, _, _, _, h => ⟨[], rfl, (labels_nil.1 h).symm⟩
  | n + 1, U, V, Y, h => by
    simp only [nestedCups, List.map_cons, List.map_map, move_comp_move, move_cup,
      Nat.add_zero] at h
    obtain ⟨_, ⟨U', V', e, hU, hX, rfl⟩, (h : Labels IsStraight _ _ _)⟩ := labels_cons.1 h
    obtain ⟨rfl, rfl⟩ := List.append_inj hX hU.symm
    obtain ⟨Z, hZ, rfl⟩ := Labels.exists_of_nestedCups (U := U ++ [e]) (V := e :: V)
      (by simpa using h)
    exact ⟨e :: Z, by simp [hZ], by simp⟩

theorem Labels.exists_of_nestedCaps : ∀ {n : ℕ} {U W V Y : List β}, W.length = 2 * n →
    Labels IsStraight ((nestedCaps n).map (PlanarPiece.move U.length)) (U ++ (W ++ V)) Y →
    ∃ Z, Z.length = n ∧ W = Z.reverse ++ Z ∧ Y = U ++ V
  | 0, _, _, _, _, hW, h => by
    obtain rfl := List.length_eq_zero_iff.1 hW
    exact ⟨[], rfl, rfl, (labels_nil.1 h).symm⟩
  | n + 1, U, W, V, Y, hW, h => by
    rw [nestedCaps_succ, List.map_cons] at h
    obtain ⟨_, ⟨U', V', e, hU, hX, rfl⟩, h⟩ := labels_cons.1 h
    obtain ⟨W₁, W₂, rfl, h₁⟩ : ∃ W₁ W₂, W = W₁ ++ W₂ ∧ W₁.length = n :=
      ⟨W.take n, W.drop n, (List.take_append_drop _ _).symm, by simp; omega⟩
    rw [List.append_assoc, ← List.append_assoc U] at hX
    obtain ⟨rfl, h₂⟩ := List.append_inj hX (by simp [hU, h₁])
    rw [List.length_append, h₁] at hW
    obtain ⟨a, b, W₂, rfl⟩ : ∃ a b W₃, W₂ = a :: b :: W₃ := by
      rcases W₂ with _ | ⟨a, _ | ⟨b, W₂⟩⟩
      · simp only [List.length_nil] at hW; omega
      · simp only [List.length_cons, List.length_nil] at hW; omega
      · exact ⟨a, b, W₂, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ : e = a ∧ b = e ∧ W₂ ++ V = V' := by simpa [eq_comm] using h₂
    rw [List.append_assoc, ← List.append_assoc W₁] at h
    obtain ⟨Z, hZ, hZ', rfl⟩ := Labels.exists_of_nestedCaps (by simp at hW ⊢; omega) h
    obtain ⟨rfl, rfl⟩ := List.append_inj hZ' (by simp [h₁, hZ])
    exact ⟨b :: W₂, by simp [hZ], by simp, rfl⟩

theorem Labels.eq_of_crossingRow {o : Bool} {x : β} {V : List β} : ∀ {W U Y : List β},
    Labels IsStraight ((crossingRow o W.length).map (PlanarPiece.move U.length))
      (U ++ x :: (W ++ V)) Y → Y = U ++ (W ++ x :: V)
  | [], _, _, h => (labels_nil.1 h).symm
  | y :: W, U, Y, h => by
    simp only [List.length_cons, crossingRow, List.map_cons, List.map_map, move_comp_move,
      move_cross, Nat.add_zero] at h
    obtain ⟨_, ⟨U', V', e, hU, hX, rfl, he₁, he₂⟩, (h : Labels IsStraight _ _ _)⟩ :=
      labels_cons.1 h
    obtain ⟨rfl, hX⟩ := List.append_inj hX hU.symm
    obtain ⟨rfl, rfl, rfl⟩ : x = e 0 ∧ y = e 1 ∧ W ++ V = V' := by simpa using hX
    rw [he₁, he₂] at h
    obtain rfl := Labels.eq_of_crossingRow (U := U ++ [e 1]) (by simpa using h)
    simp

theorem Labels.eq_of_grid {o : Bool} {W' V : List β} : ∀ {W U Y : List β},
    Labels IsStraight ((grid o W.length W'.length).map (PlanarPiece.move U.length))
      (U ++ (W ++ (W' ++ V))) Y → Y = U ++ (W' ++ (W ++ V))
  | [], _, _, h => (labels_nil.1 h).symm
  | x :: W, U, Y, h => by
    simp only [List.length_cons, grid, List.map_append, List.map_map,
      move_comp_move] at h
    obtain ⟨_, h₁, (h₂ : Labels IsStraight _ _ _)⟩ := labels_append.1 h
    obtain rfl := Labels.eq_of_grid (U := U ++ [x]) (by simpa using h₁)
    exact Labels.eq_of_crossingRow (by simpa using h₂)

end FoamCat
