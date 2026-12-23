/-
Turnbacks on neighbouring parallels slide through a cabled crossing, cup or cap.
-/
import Canon.Lemmas.FoamCategories.Kirby.WordMoves

/-!
# Turnbacks slide through cables of a crossing, a cup and a cap

A turnback on two neighbouring parallels at one end of a cabled strand is moved to the other
end: through a grid of crossings by exchanges and passages of crossing pairs, through nested
cups or caps by exchanges and zigzags.  Each identity follows by induction on the parallels, the
inductive step being the same words with one strand more on the left.

## Main definitions

* `FoamCat.turnback`: the turnback joining two multiplicities at a place.
* `FoamCat.grid`, `FoamCat.nestedCups`, `FoamCat.nestedCaps`: cables of a piece, as words.

## Main results

* `FoamCat.grid_turnback_left`, `FoamCat.grid_turnback_right`: turnbacks above a grid go below.
* `FoamCat.nestedCups_cup_left`, `FoamCat.nestedCups_cup_right`: above nested cups.
* `FoamCat.cap_nestedCaps_left`, `FoamCat.cap_nestedCaps_right`: below nested caps.
-/

namespace FoamCat

open PlanarPiece

/-- The word that joins `A` parallels below to `B` above by a turnback at the place `c`. -/
def turnback (c A B : ℕ) : List PlanarPiece :=
  if B = A + 2 then [.cup c] else if A = B + 2 then [.cap c] else []

/-- Two multiplicities are joined by at most one turnback at the place `c`. -/
def IsTurnback (c A B : ℕ) : Prop :=
  B = A ∨ (B = A + 2 ∧ c ≤ A) ∨ (A = B + 2 ∧ c ≤ B)

theorem IsTurnback.fits {c A B : ℕ} (h : IsTurnback c A B) :
    Fits A (turnback c A B) ∧ wordAfter A (turnback c A B) = B := by
  rcases h with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [turnback, if_neg (by omega), if_neg (by omega)]
    exact ⟨trivial, rfl⟩
  · rw [turnback, if_pos rfl]
    exact ⟨⟨by simpa [place, ins] using h, trivial⟩, rfl⟩
  · rw [turnback, if_neg (by omega), if_pos rfl]
    exact ⟨⟨by simp [place, ins]; omega, trivial⟩, rfl⟩

theorem map_move_turnback (c d A B : ℕ) :
    (turnback c A B).map (PlanarPiece.move d) = turnback (d + c) A B := by
  unfold turnback
  split_ifs <;> simp

/-- The strand on the left crosses `B` strands. -/
def crossingRow (o : Bool) : ℕ → List PlanarPiece
  | 0 => []
  | B + 1 => .cross 0 o :: (crossingRow o B).map (PlanarPiece.move 1)

/-- `A` strands on the left cross `B` on the right, the strand next to them first. -/
def grid (o : Bool) : ℕ → ℕ → List PlanarPiece
  | 0, _ => []
  | A + 1, B => (grid o A B).map (PlanarPiece.move 1) ++ crossingRow o B

/-- `n` nested cups, the outermost first. -/
def nestedCups : ℕ → List PlanarPiece
  | 0 => []
  | n + 1 => .cup 0 :: (nestedCups n).map (PlanarPiece.move 1)

/-- `n` nested caps, the innermost first. -/
def nestedCaps : ℕ → List PlanarPiece
  | 0 => []
  | n + 1 => (nestedCaps n).map (PlanarPiece.move 1) ++ [.cap 0]

variable (o : Bool)

theorem fits_crossingRow : ∀ B : ℕ,
    Fits (B + 1) (crossingRow o B) ∧ wordAfter (B + 1) (crossingRow o B) = B + 1
  | 0 => ⟨trivial, rfl⟩
  | B + 1 => by
    obtain ⟨h, h'⟩ := fits_crossingRow B
    refine ⟨⟨by simp [place, ins], ?_⟩, ?_⟩
    · simpa [PlanarPiece.after, Nat.add_comm 1] using h.move 1
    · simpa [crossingRow, wordAfter, PlanarPiece.after, h', Nat.add_comm 1] using h.wordAfter_move 1

theorem fits_grid : ∀ A B : ℕ, Fits (A + B) (grid o A B) ∧ wordAfter (A + B) (grid o A B) = A + B
  | 0, _ => ⟨trivial, rfl⟩
  | A + 1, B => by
    obtain ⟨h, h'⟩ := fits_grid A B
    obtain ⟨r, r'⟩ := fits_crossingRow o B
    have e : A + 1 + B = 1 + (A + B) := by omega
    have e' : A + 1 + B = B + 1 + A := by omega
    rw [grid, fits_append, wordAfter_append, e, h.wordAfter_move 1, h', ← e, e']
    refine ⟨⟨by rw [← e', e]; exact h.move 1, r.pad A⟩, ?_⟩
    rw [r.wordAfter_pad A, r']

theorem fits_nestedCups : ∀ n : ℕ, Fits 0 (nestedCups n) ∧ wordAfter 0 (nestedCups n) = 2 * n
  | 0 => ⟨trivial, rfl⟩
  | n + 1 => by
    obtain ⟨h, h'⟩ := fits_nestedCups n
    refine ⟨⟨by simp [place, ins], (h.move 1).pad 1⟩, ?_⟩
    show wordAfter (1 + 0 + 1) _ = _
    rw [(h.move 1).wordAfter_pad 1, h.wordAfter_move 1, h']
    omega

theorem fits_nestedCaps : ∀ n : ℕ, Fits (2 * n) (nestedCaps n) ∧
    wordAfter (2 * n) (nestedCaps n) = 0
  | 0 => ⟨trivial, rfl⟩
  | n + 1 => by
    obtain ⟨h, h'⟩ := fits_nestedCaps n
    have hw := (h.move 1).wordAfter_pad 1
    rw [h.wordAfter_move 1, h'] at hw
    have e : 2 * (n + 1) = 1 + 2 * n + 1 := by omega
    rw [nestedCaps, fits_append, wordAfter_append, e, hw]
    exact ⟨⟨(h.move 1).pad 1, by simp [place, ins], trivial⟩, rfl⟩

theorem map_move_crossingRow_succ (B d : ℕ) :
    (crossingRow o (B + 1)).map (PlanarPiece.move d) =
      .cross d o :: (crossingRow o B).map (PlanarPiece.move (d + 1)) := by
  simp [crossingRow]

/-! ### Turnbacks and one row -/

/-- A cap on two of the crossed strands above a row goes below it. -/
theorem crossingRow_cap : ∀ {B a : ℕ}, a ≤ B →
    WordMove (B + 3) (crossingRow o (B + 2) ++ [.cap a]) (.cap (a + 1) :: crossingRow o B)
  | B, 0, _ => by
    have hI := WordMove.interchange (m := 2) (w := [.cap 0]) (v := crossingRow o B)
      ⟨by simp [place, ins], trivial⟩ (fits_crossingRow o B).1
    simp [wordAfter, PlanarPiece.after] at hI
    have h₁ : WordMove (B + 3) ([.cross 0 o, .cross 1 o] ++
          ((crossingRow o B).map (PlanarPiece.move 2) ++ [.cap 0]))
        ([.cross 0 o, .cross 1 o] ++ (.cap 0 :: crossingRow o B)) := by
      refine WordMove.append_left ⟨by simp [place, ins], by simp [place, ins, PlanarPiece.after],
        trivial⟩ ?_
      simpa [wordAfter, PlanarPiece.after, show B + 3 = 2 + (B + 1) by omega] using hI.symm
    have h₂ := (WordMove.pairCap (n := B + 3) (i := 0) (j := 1) o (Or.inr rfl) (by omega)
      (by omega)).append (crossingRow o B)
    simpa [crossingRow] using h₁.trans h₂
  | 0, _ + 1, h => absurd h (by omega)
  | B + 1, a + 1, h => by
    have ih := (crossingRow_cap (B := B) (a := a) (by omega)).move 1
    have e : crossingRow o (B + 3) =
        .cross 0 o :: (crossingRow o (B + 2)).map (PlanarPiece.move 1) :=
      rfl
    rw [List.map_append] at ih
    simp only [List.map_cons, List.map_nil, move_cap, Nat.add_comm 1] at ih
    have h₁ := WordMove.cons (n := B + 4) (.cross 0 o) (by simp [place, ins]) ih
    have h₂ := (WordMove.exchange (n := B + 4) (.cross 0 o) (.cap a)
      (by simp [place, ins]; omega)).append ((crossingRow o B).map (PlanarPiece.move 1))
    simp [place, ins, outs, Nat.add_comm 2] at h₂
    simpa [e, crossingRow] using h₁.trans h₂

/-- A cup on two of the crossed strands above a row goes below it. -/
theorem crossingRow_cup : ∀ {B a : ℕ}, a ≤ B →
    WordMove (B + 1) (crossingRow o B ++ [.cup a]) (.cup (a + 1) :: crossingRow o (B + 2))
  | B, 0, _ => by
    have hI := WordMove.interchange (m := 0) (w := [.cup 0]) (v := crossingRow o B)
      ⟨by simp [place, ins], trivial⟩ (fits_crossingRow o B).1
    simp [wordAfter, PlanarPiece.after] at hI
    have h₂ := (WordMove.pairCup (n := B + 1) (i := 1) (j := 0) o (Or.inl rfl) (by omega)
      (by omega)).append ((crossingRow o B).map (PlanarPiece.move 2))
    simpa [crossingRow] using
      (h₂.trans hI).symm
  | 0, _ + 1, h => absurd h (by omega)
  | B + 1, a + 1, h => by
    have ih := (crossingRow_cup (B := B) (a := a) (by omega)).move 1
    rw [List.map_append] at ih
    simp only [List.map_cons, List.map_nil, move_cup, Nat.add_comm 1] at ih
    have h₁ := WordMove.cons (n := B + 2) (.cross 0 o) (by simp [place, ins]) ih
    have h₂ := (WordMove.exchange (n := B + 2) (.cross 0 o) (.cup a)
      (by simp [place, ins]; omega)).append
        ((crossingRow o (B + 2)).map (PlanarPiece.move 1))
    simp [place, ins, outs, Nat.add_comm 2] at h₂
    simpa [crossingRow] using h₁.trans h₂

/-- A cap on the two crossing strands above two rows goes below them. -/
theorem crossingRow_crossingRow_cap : ∀ B : ℕ,
    WordMove (B + 2) ((crossingRow o B).map (PlanarPiece.move 1) ++ crossingRow o B ++ [.cap B])
      [.cap 0]
  | 0 => WordMove.refl _ _
  | B + 1 => by
    obtain ⟨r, r'⟩ := fits_crossingRow o B
    have hI := WordMove.interchange (m := 2) (w := [.cross 0 o]) (v := crossingRow o B)
      ⟨by simp [place, ins], trivial⟩ r
    simp [wordAfter, PlanarPiece.after] at hI
    have h₁ := (WordMove.cons (n := 2 + (B + 1)) (.cross 1 o) (by simp [place, ins]; omega)
        hI.symm).append
      ((crossingRow o B).map (PlanarPiece.move 1) ++ [.cap (B + 1)])
    have h₂ : WordMove (2 + (B + 1)) ([.cross 1 o, .cross 0 o] ++
        ((crossingRow o B).map (PlanarPiece.move 1) ++ crossingRow o B ++ [PlanarPiece.cap B]).map
          (PlanarPiece.move 1))
        ([PlanarPiece.cross 1 o, PlanarPiece.cross 0 o] ++ [PlanarPiece.cap 1]) := by
      refine WordMove.append_left ⟨by simp [place, ins]; omega,
        by simp [place, ins, PlanarPiece.after], trivial⟩ ?_
      simpa [wordAfter, PlanarPiece.after, show 2 + (B + 1) = 1 + (B + 2) by omega] using
        (crossingRow_crossingRow_cap B).move 1
    have h₃ := WordMove.pairCap (n := 2 + (B + 1)) (i := 1) (j := 0) o (Or.inl rfl) (by omega)
      (by omega)
    simp [Nat.add_comm 1 B] at h₂
    simp at h₁
    rw [show B + 1 + 2 = 2 + (B + 1) by omega]
    simp [crossingRow, List.append_assoc]
    exact h₁.trans (h₂.trans h₃)

/-- A cup below two rows goes above them. -/
theorem cup_crossingRow_crossingRow : ∀ B : ℕ,
    WordMove B (.cup 0 :: ((crossingRow o B).map (PlanarPiece.move 1) ++ crossingRow o B))
      [.cup B]
  | 0 => WordMove.refl _ _
  | B + 1 => by
    obtain ⟨r, r'⟩ := fits_crossingRow o B
    have hI := WordMove.interchange (m := 2) (w := [.cross 0 o]) (v := crossingRow o B)
      ⟨by simp [place, ins], trivial⟩ r
    simp [wordAfter, PlanarPiece.after] at hI
    have h₁ := WordMove.cons (n := B + 1) (.cup 0) (by simp [place, ins])
      (WordMove.cons (n := B + 3) (.cross 1 o) (by simp [place, ins])
        (show WordMove (B + 3) _ _ by
          rw [show B + 3 = 2 + (B + 1) by omega]
          exact hI.symm.append ((crossingRow o B).map (PlanarPiece.move 1))))
    have h₂ := (WordMove.pairCup (n := B + 1) (i := 0) (j := 1) o (Or.inr rfl) (by omega)
      (by omega)).append (((crossingRow o B).map (PlanarPiece.move 1) ++ crossingRow o B).map
        (PlanarPiece.move 1))
    have h₃ := (cup_crossingRow_crossingRow B).move 1
    simp at h₁ h₂
    simp [Nat.add_comm 1] at h₃
    simp [crossingRow]
    exact h₁.trans (h₂.trans h₃)

/-! ### Turnbacks and grids -/

/-- **A turnback on the crossed strands above a grid goes below it.** -/
theorem grid_turnback_right {c B C : ℕ} (h : IsTurnback c B C) : ∀ A : ℕ,
    WordMove (A + B) (grid o A B ++ turnback c B C) (turnback (A + c) B C ++ grid o A C)
  | 0 => by simpa [grid] using WordMove.refl _ _
  | A + 1 => by
    have hrow : WordMove (B + 1) (crossingRow o B ++ turnback c B C)
        ((turnback c B C).map (PlanarPiece.move 1) ++ crossingRow o C) := by
      rcases h with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · simpa [turnback] using WordMove.refl _ _
      · simpa [turnback, Nat.add_comm 1] using crossingRow_cup o h
      · simpa [turnback, Nat.add_comm 1, show C ≠ C + 2 + 2 by omega] using
          crossingRow_cap o (a := c) (B := C) h
    obtain ⟨g, g'⟩ := fits_grid o A B
    have e : A + 1 + B = 1 + (A + B) := by omega
    have h₁ : WordMove (A + 1 + B) (grid o (A + 1) B ++ turnback c B C)
        ((grid o A B).map (PlanarPiece.move 1) ++
          ((turnback c B C).map (PlanarPiece.move 1) ++ crossingRow o C)) := by
      rw [grid, List.append_assoc]
      refine WordMove.append_left (e ▸ g.move 1) ?_
      rw [e, g.wordAfter_move 1, g', show 1 + (A + B) = B + 1 + A by omega]
      exact hrow.pad A
    refine h₁.trans ?_
    rw [← List.append_assoc, ← List.map_append, e]
    refine (((grid_turnback_right h A).move 1).append _).trans (WordMove.of_eq ?_)
    rw [List.map_append, map_move_turnback, grid, List.append_assoc,
      show 1 + (A + c) = A + 1 + c by omega]

/-- A turnback to the right of one more crossing strand. -/
theorem grid_turnback_step {X X' c c' A A' B : ℕ} (hf : IsTurnback c (B + A) (B + A'))
    (h : WordMove (A + B) (grid o A B ++ turnback c X X') (turnback c' X X' ++ grid o A' B))
    (hc : B ≤ c) (hX : turnback (c - B) X X' = turnback (c - B) A A') :
    WordMove (A + 1 + B) (grid o (A + 1) B ++ turnback (c + 1) X X')
      (turnback (c' + 1) X X' ++ grid o (A' + 1) B) := by
  obtain ⟨r, r'⟩ := fits_crossingRow o B
  obtain ⟨g, g'⟩ := fits_grid o A B
  have hA : IsTurnback (c - B) A A' := by
    rcases hf with e | ⟨e, hle⟩ | ⟨e, hle⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hI := WordMove.interchange r hA.fits.1
  rw [map_move_turnback, map_move_turnback, r'] at hI
  have ec : B + 1 + (c - B) = c + 1 := by omega
  rw [ec] at hI
  have hX' : turnback (c + 1) A A' = turnback (c + 1) X X' := by
    rw [← ec, ← map_move_turnback, ← map_move_turnback, hX]
  rw [hX'] at hI
  have e : A + 1 + B = 1 + (A + B) := by omega
  have h₁ : WordMove (A + 1 + B) (grid o (A + 1) B ++ turnback (c + 1) X X')
      ((grid o A B).map (PlanarPiece.move 1) ++ (turnback (c + 1) X X' ++ crossingRow o B)) := by
    rw [grid, List.append_assoc]
    refine WordMove.append_left (e ▸ g.move 1) ?_
    rw [e, g.wordAfter_move 1, g', show 1 + (A + B) = B + 1 + A by omega]
    exact hI
  refine h₁.trans ?_
  rw [← List.append_assoc, show c + 1 = 1 + c by omega, ← map_move_turnback, ← List.map_append, e]
  refine ((h.move 1).append _).trans (WordMove.of_eq ?_)
  rw [List.map_append, map_move_turnback, grid, List.append_assoc, Nat.add_comm 1 c']

/-- A cap on crossing strands above a grid goes below it. -/
theorem grid_cap_left (B : ℕ) : ∀ {A a : ℕ}, a ≤ A →
    WordMove (A + 2 + B) (grid o (A + 2) B ++ [.cap (B + a)]) (.cap a :: grid o A B)
  | A, 0, _ => by
    obtain ⟨g, g'⟩ := fits_grid o A B
    have e : A + 2 + B = 2 + (A + B) := by omega
    have h₁ : WordMove (A + 2 + B) ((grid o A B).map (PlanarPiece.move 2) ++
        ((crossingRow o B).map (PlanarPiece.move 1) ++ crossingRow o B ++ [.cap B]))
        ((grid o A B).map (PlanarPiece.move 2) ++ [.cap 0]) := by
      refine WordMove.append_left (e ▸ g.move 2) ?_
      rw [e, g.wordAfter_move 2, g', show 2 + (A + B) = B + 2 + A by omega]
      exact (crossingRow_crossingRow_cap o B).pad A
    have h₂ := WordMove.interchange (m := 2) (w := [.cap 0]) (v := grid o A B)
      ⟨by simp [place, ins], trivial⟩ g
    simp [wordAfter, PlanarPiece.after] at h₂
    rw [e] at h₁ ⊢
    simpa [grid, List.append_assoc] using h₁.trans h₂.symm
  | 0, _ + 1, h => absurd h (by omega)
  | A + 1, a + 1, h => by
    have ih := grid_cap_left B (A := A) (a := a) (by omega)
    simpa [turnback, Nat.add_assoc, show A ≠ A + 2 + 2 by omega] using
      grid_turnback_step o (X := A + 2) (X' := A) (c := B + a) (c' := a) (A := A + 2) (A' := A)
        (Or.inr (Or.inr ⟨by omega, by omega⟩))
        (by simpa [turnback, show A ≠ A + 2 + 2 by omega] using ih) (by omega) rfl

/-- A cup on crossing strands above a grid goes below it. -/
theorem grid_cup_left (B : ℕ) : ∀ {A a : ℕ}, a ≤ A →
    WordMove (A + B) (grid o A B ++ [.cup (B + a)]) (.cup a :: grid o (A + 2) B)
  | A, 0, _ => by
    obtain ⟨g, g'⟩ := fits_grid o A B
    have h₁ := WordMove.interchange (m := 0) (w := [.cup 0]) (v := grid o A B)
      ⟨by simp [place, ins], trivial⟩ g
    simp [wordAfter, PlanarPiece.after] at h₁
    have h₂ : WordMove (A + B) (grid o A B ++ (.cup 0 ::
        ((crossingRow o B).map (PlanarPiece.move 1) ++ crossingRow o B)))
        (grid o A B ++ [.cup B]) := by
      refine WordMove.append_left g ?_
      rw [g', Nat.add_comm A B]
      exact (cup_crossingRow_crossingRow o B).pad A
    have h₃ := (h₁.append ((crossingRow o B).map (PlanarPiece.move 1) ++ crossingRow o B)).trans
      (WordMove.of_eq (List.append_assoc _ _ _))
    simpa [grid, List.append_assoc] using
      ((h₃.trans h₂)).symm
  | 0, _ + 1, h => absurd h (by omega)
  | A + 1, a + 1, h => by
    have ih := grid_cup_left B (A := A) (a := a) (by omega)
    simpa [turnback, Nat.add_assoc, show A ≠ A + 2 + 2 by omega] using
      grid_turnback_step o (X := A) (X' := A + 2) (c := B + a) (c' := a) (A := A) (A' := A + 2)
        (Or.inr (Or.inl ⟨by omega, by omega⟩)) (by simpa [turnback] using ih) (by omega) rfl

/-- **A turnback on the crossing strands above a grid goes below it.** -/
theorem grid_turnback_left {c A C : ℕ} (h : IsTurnback c A C) (B : ℕ) :
    WordMove (A + B) (grid o A B ++ turnback (B + c) A C) (turnback c A C ++ grid o C B) := by
  rcases h with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · simpa [turnback] using WordMove.refl _ _
  · simpa [turnback] using grid_cup_left o B h
  · simpa [turnback, show C ≠ C + 2 + 2 by omega] using grid_cap_left o B h

/-! ### Turnbacks and nested cups and caps -/

/-- **A cup on the right legs of nested cups is a cap on the left legs of two more.** -/
theorem nestedCups_cup_right : ∀ {n a : ℕ}, a ≤ n →
    WordMove 0 (nestedCups n ++ [.cup (2 * n - a)]) (nestedCups (n + 2) ++ [.cap a])
  | n, 0, _ => by
    obtain ⟨f, f'⟩ := fits_nestedCups n
    have h₁ := WordMove.interchange (m' := 0) (v := [.cup 0]) f ⟨by simp [place, ins], trivial⟩
    simp [f'] at h₁
    have h₂ := WordMove.interchange (m := 2) (w := [.cap 0]) (v := nestedCups n)
      ⟨by simp [place, ins], trivial⟩ f
    simp [wordAfter, PlanarPiece.after] at h₂
    have h₃ : WordMove 0 ([.cup 0, .cup 1] ++
        ((nestedCups n).map (PlanarPiece.move 2) ++ [.cap 0]))
        ([.cup 0, .cup 1] ++ (.cap 0 :: nestedCups n).map id) := by
      refine WordMove.append_left ⟨by simp [place, ins], by simp [place, ins, PlanarPiece.after],
        trivial⟩ ?_
      simpa [wordAfter, PlanarPiece.after] using h₂.symm.pad 2
    have h₄ := WordMove.cons (n := 0) (.cup 0) (by simp [place, ins])
      ((WordMove.zigzag (n := 2) (i := 0) (j := 1) (Or.inr rfl) (by omega) (by omega)).append
        (nestedCups n))
    simp [nestedCups] at h₃ ⊢
    exact h₁.trans ((h₃.trans h₄)).symm
  | 0, _ + 1, h => absurd h (by omega)
  | n + 1, a + 1, h => by
    have ih := (((nestedCups_cup_right (n := n) (a := a) (by omega)).move 1).pad 1)
    have h' := WordMove.cons (n := 0) (.cup 0) (by simp [place, ins]) ih
    simp [List.map_append] at h'
    have e : 2 * (n + 1) - (a + 1) = 1 + (2 * n - a) := by omega
    rw [e, show a + 1 = 1 + a by omega]
    simpa [nestedCups] using h'

/-- **A cup on the left legs of nested cups is a cap on the right legs of two more.** -/
theorem nestedCups_cup_left : ∀ {n a : ℕ}, a ≤ n →
    WordMove 0 (nestedCups n ++ [.cup a]) (nestedCups (n + 2) ++ [.cap (2 * n + 2 - a)])
  | n, 0, _ => by
    obtain ⟨f, f'⟩ := fits_nestedCups n
    have h₁ := WordMove.interchange (m := 0) (w := [.cup 0]) (v := nestedCups n)
      ⟨by simp [place, ins], trivial⟩ f
    simp [wordAfter, PlanarPiece.after] at h₁
    have h₂ := (WordMove.interchange (v := [.cap 0]) (m' := 2) f
      ⟨by simp [place, ins], trivial⟩).move 2
    simp [f', List.map_append] at h₂
    have h₃ : WordMove 0 ([.cup 0, .cup 1] ++
        ((nestedCups n).map (PlanarPiece.move 2) ++ [.cap (2 + 2 * n)]))
        ([.cup 0, .cup 1] ++ (.cap 2 :: (nestedCups n).map (PlanarPiece.move 2))) := by
      refine WordMove.append_left ⟨by simp [place, ins], by simp [place, ins, PlanarPiece.after],
        trivial⟩ ?_
      simpa [wordAfter, PlanarPiece.after] using h₂
    have h₄ := WordMove.cons (n := 0) (.cup 0) (by simp [place, ins])
      ((WordMove.zigzag (n := 2) (i := 2) (j := 1) (Or.inl rfl) (by omega) (by omega)).append
        ((nestedCups n).map (PlanarPiece.move 2)))
    simp [nestedCups, Nat.add_comm 2] at h₃ ⊢
    simp at h₄
    exact h₁.symm.trans ((h₃.trans h₄)).symm
  | 0, _ + 1, h => absurd h (by omega)
  | n + 1, a + 1, h => by
    have ih := (((nestedCups_cup_left (n := n) (a := a) (by omega)).move 1).pad 1)
    have h' := WordMove.cons (n := 0) (.cup 0) (by simp [place, ins]) ih
    simp [List.map_append] at h'
    have e : 2 * (n + 1) + 2 - (a + 1) = 1 + (2 * n + 2 - a) := by omega
    rw [e, show a + 1 = 1 + a by omega]
    simpa [nestedCups] using h'

/-- A move wrapped in one more nested cap. -/
theorem wordMove_wrap_cap {m : ℕ} {p q : PlanarPiece} {u v : ℕ}
    (h : WordMove m (p :: nestedCaps u) (q :: nestedCaps v)) :
    WordMove (1 + m + 1) (p.move 1 :: nestedCaps (u + 1)) (q.move 1 :: nestedCaps (v + 1)) := by
  simpa [nestedCaps, List.map_cons] using ((h.move 1).pad 1).append [.cap 0]

/-- **A cap on the right legs of nested caps is a cup on the left legs of two more.** -/
theorem cap_nestedCaps_right : ∀ {n a : ℕ}, a ≤ n →
    WordMove (2 * n + 2) (.cap (2 * n - a) :: nestedCaps n) (.cup a :: nestedCaps (n + 2))
  | n, 0, _ => by
    obtain ⟨f, f'⟩ := fits_nestedCaps n
    have h₁ := WordMove.interchange (v := [.cap 0]) (m' := 2) f ⟨by simp [place, ins], trivial⟩
    simp [f'] at h₁
    have h₂ := WordMove.interchange (m := 0) (w := [.cup 0]) (v := nestedCaps n)
      ⟨by simp [place, ins], trivial⟩ (f.pad 2)
    simp [wordAfter, PlanarPiece.after] at h₂
    have h₃ : WordMove (2 * n + 2) (nestedCaps n ++ [.cup 0, .cap 1, .cap 0])
        (nestedCaps n ++ [.cap 0]) := by
      refine WordMove.append_left (f.pad 2) ?_
      rw [f.wordAfter_pad 2, f']
      exact (WordMove.zigzag (n := 2) (i := 1) (j := 0) (Or.inl rfl) (by omega) (by omega)).append
        [.cap 0]
    have h₄ := (h₂.append [.cap 1, .cap 0]).trans
      (WordMove.of_eq (List.append_assoc _ _ _))
    simp [nestedCaps, List.append_assoc]
    simp at h₄
    exact h₁.symm.trans ((h₄.trans h₃)).symm
  | 0, _ + 1, h => absurd h (by omega)
  | n + 1, a + 1, h => by
    have h' := wordMove_wrap_cap (cap_nestedCaps_right (n := n) (a := a) (by omega))
    simp only [move_cup, move_cap] at h'
    rw [show 2 * (n + 1) - (a + 1) = 1 + (2 * n - a) by omega, show a + 1 = 1 + a by omega,
      show 2 * (n + 1) + 2 = 1 + (2 * n + 2) + 1 by omega]
    exact h'

/-- **A cap on the left legs of nested caps is a cup on the right legs of two more.** -/
theorem cap_nestedCaps_left : ∀ {n a : ℕ}, a ≤ n →
    WordMove (2 * n + 2) (.cap a :: nestedCaps n) (.cup (2 * n + 2 - a) :: nestedCaps (n + 2))
  | n, 0, _ => by
    obtain ⟨f, f'⟩ := fits_nestedCaps n
    have h₁ := WordMove.interchange (m := 2) (w := [.cap 0]) (v := nestedCaps n)
      ⟨by simp [place, ins], trivial⟩ f
    simp [wordAfter, PlanarPiece.after, Nat.add_comm 2 (2 * n)] at h₁
    have h₂ := ((WordMove.interchange (v := [.cup 0]) (m' := 0) f
      ⟨by simp [place, ins], trivial⟩).move 2).append [.cap 1, .cap 0]
    simp [f', List.map_append, Nat.add_comm 2 (2 * n)] at h₂
    have h₃ : WordMove (2 * n + 2) ((nestedCaps n).map (PlanarPiece.move 2) ++
        [.cup 2, .cap 1, .cap 0]) ((nestedCaps n).map (PlanarPiece.move 2) ++ [.cap 0]) := by
      refine WordMove.append_left (Nat.add_comm 2 (2 * n) ▸ f.move 2) ?_
      rw [Nat.add_comm, f.wordAfter_move 2, f']
      exact (WordMove.zigzag (n := 2) (i := 1) (j := 2) (Or.inr rfl) (by omega) (by omega)).append
        [.cap 0]
    simp [nestedCaps, List.append_assoc]
    exact h₁.trans (h₂.symm.trans h₃).symm
  | 0, _ + 1, h => absurd h (by omega)
  | n + 1, a + 1, h => by
    have h' := wordMove_wrap_cap (cap_nestedCaps_left (n := n) (a := a) (by omega))
    simp only [move_cup, move_cap] at h'
    rw [show 2 * (n + 1) + 2 - (a + 1) = 1 + (2 * n + 2 - a) by omega,
      show a + 1 = 1 + a by omega, show 2 * (n + 1) + 2 = 1 + (2 * n + 2) + 1 by omega]
    exact h'

end FoamCat
