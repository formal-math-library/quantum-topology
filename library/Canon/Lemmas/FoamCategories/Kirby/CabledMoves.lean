import Canon.Lemmas.FoamCategories.Kirby.IsotopyWordMoves
import Canon.Lemmas.FoamCategories.Kirby.TurnbackSlide

/-!
# Cabled moves of planar words

A bundle of parallels that passes over, or under, everything passes every word.  From this the
cables of the moves of layered diagrams follow: the grids of two crossing bundles are inverse,
three bundles satisfy the third move, nested cups and caps straighten, and a bundle passes
through nested cups and caps.

## Main results

* `FoamCat.IsotopyMove.grid_word`: a bundle passes a word.
* `FoamCat.IsotopyMove.grid_grid`: the second move of cables.
* `FoamCat.IsotopyMove.grid_r3`: the third move of cables.
* `FoamCat.IsotopyMove.nested_zigzag`, `FoamCat.IsotopyMove.nested_zigzag'`: the zigzags.
* `FoamCat.IsotopyMove.grid_nestedCaps`, `FoamCat.IsotopyMove.nestedCups_grid`: the slides.
-/

namespace FoamCat

open PlanarPiece

variable (o : Bool)

/-- No crossed bundle, no crossing. -/
theorem grid_zero_right : ∀ A : ℕ, grid o A 0 = []
  | 0 => rfl
  | A + 1 => by simp [grid, grid_zero_right A, crossingRow]

/-- A row of crossings in two parts. -/
theorem crossingRow_add : ∀ B B' : ℕ,
    crossingRow o (B + B') = crossingRow o B ++ (crossingRow o B').map (PlanarPiece.move B)
  | 0, B' => by simp [crossingRow]
  | B + 1, B' => by
    rw [Nat.add_right_comm, crossingRow, crossingRow_add B B', crossingRow]
    simp [List.map_map, Function.comp_def, Nat.add_comm 1]

/-- A bundle in two parts, the strands next to the crossed bundle first. -/
theorem grid_add (B : ℕ) : ∀ A A' : ℕ,
    grid o (A + A') B = (grid o A' B).map (PlanarPiece.move A) ++ grid o A B
  | 0, A' => by simp [grid]
  | A + 1, A' => by
    rw [Nat.add_right_comm, grid, grid_add B A A', grid]
    simp [List.map_map, Function.comp_def, Nat.add_comm 1]

/-- The innermost cup last. -/
theorem nestedCups_succ : ∀ n : ℕ, nestedCups (n + 1) = nestedCups n ++ [.cup n]
  | 0 => rfl
  | n + 1 => by
    conv_lhs => rw [nestedCups, nestedCups_succ n]
    simp [nestedCups, Nat.add_comm 1]

/-- The innermost cap first. -/
theorem nestedCaps_succ : ∀ n : ℕ, nestedCaps (n + 1) = .cap n :: nestedCaps n
  | 0 => rfl
  | n + 1 => by
    conv_lhs => rw [nestedCaps, nestedCaps_succ n]
    simp [nestedCaps, Nat.add_comm 1]

namespace IsotopyMove

/-- A strand passes a crossing of the strands it crosses. -/
theorem crossingRow_cross (o' : Bool) : ∀ {B a : ℕ}, a ≤ B →
    IsotopyMove (B + 3) (crossingRow o (B + 2) ++ [.cross a o'])
      (.cross (a + 1) o' :: crossingRow o (B + 2))
  | B, 0, _ => by
    have hI := WordMove.interchange (m := 2) (w := [.cross 0 o']) (v := crossingRow o B)
      ⟨by simp [place, ins], trivial⟩ (fits_crossingRow o B).1
    simp [wordAfter, PlanarPiece.after] at hI
    have h₁ : IsotopyMove (B + 3) ([.cross 0 o, .cross 1 o] ++
          ((crossingRow o B).map (PlanarPiece.move 2) ++ [.cross 0 o']))
        ([.cross 0 o, .cross 1 o] ++
          (.cross 0 o' :: (crossingRow o B).map (PlanarPiece.move 2))) := by
      refine append_left ⟨by simp [place, ins], by simp [place, ins, PlanarPiece.after], trivial⟩
        (of_wordMove ?_)
      simpa [wordAfter, PlanarPiece.after, show B + 3 = 2 + (B + 1) by omega] using hI.symm
    have h₂ := (r3_mixed (n := B + 3) (i := 0) o o' (by omega)).append
      ((crossingRow o B).map (PlanarPiece.move 2))
    simpa [crossingRow] using h₁.trans h₂
  | 0, _ + 1, h => absurd h (by omega)
  | B + 1, a + 1, h => by
    have ih := (crossingRow_cross o' (B := B) (a := a) (by omega)).move 1
    have e : crossingRow o (B + 3) =
        .cross 0 o :: (crossingRow o (B + 2)).map (PlanarPiece.move 1) :=
      rfl
    rw [List.map_append] at ih
    simp only [List.map_cons, List.map_nil, move_cross, Nat.add_comm 1] at ih
    have h₁ := IsotopyMove.cons (n := B + 4) (.cross 0 o) (by simp [place, ins]) ih
    have h₂ := (of_wordMove (WordMove.exchange (n := B + 4) (.cross 0 o) (.cross a o')
      (by simp [place, ins]; omega))).append ((crossingRow o (B + 2)).map (PlanarPiece.move 1))
    simp [place, ins, outs, Nat.add_comm 2] at h₂
    simpa [e, crossingRow] using h₁.trans h₂

/-- A strand passes a piece among the strands it crosses. -/
theorem crossingRow_piece {B : ℕ} {p : PlanarPiece} (hp : p.place + p.ins ≤ B) :
    IsotopyMove (B + 1) (crossingRow o B ++ [p]) (p.move 1 :: crossingRow o (p.after B)) := by
  rcases p with a | a | ⟨a, o'⟩ <;> simp only [place, ins] at hp
  · simpa [PlanarPiece.after, Nat.add_comm 1] using of_wordMove (crossingRow_cup o hp)
  · obtain ⟨B, rfl⟩ : ∃ C, B = C + 2 := ⟨B - 2, by omega⟩
    simpa [PlanarPiece.after, Nat.add_comm 1] using
      of_wordMove (crossingRow_cap o (show a ≤ B by omega))
  · obtain ⟨B, rfl⟩ : ∃ C, B = C + 2 := ⟨B - 2, by omega⟩
    simpa [PlanarPiece.after, Nat.add_comm 1] using crossingRow_cross o o' (show a ≤ B by omega)

/-- A strand passes a word on the strands it crosses. -/
theorem crossingRow_word : ∀ {B : ℕ} {w : List PlanarPiece}, Fits B w →
    IsotopyMove (B + 1) (crossingRow o B ++ w)
      (w.map (PlanarPiece.move 1) ++ crossingRow o (wordAfter B w))
  | B, [], _ => by simpa [wordAfter] using refl (B + 1) (crossingRow o B)
  | B, p :: w, h => by
    have h₂ : IsotopyMove (B + 1) (p.move 1 :: (crossingRow o (p.after B) ++ w))
        (p.move 1 :: (w.map (PlanarPiece.move 1) ++ crossingRow o (wordAfter (p.after B) w))) := by
      refine cons _ (by have := h.1; simp only [place_move, ins_move]; omega) ?_
      rw [Nat.add_comm B 1, after_move h.1, Nat.add_comm]
      exact crossingRow_word h.2
    simpa [wordAfter] using ((crossingRow_piece o h.1).append w).trans (by simpa using h₂)

/-- **A bundle passes every word** among the strands it crosses, over or under all of them. -/
theorem grid_word {B : ℕ} {w : List PlanarPiece} (h : Fits B w) : ∀ S : ℕ,
    IsotopyMove (S + B) (grid o S B ++ w)
      (w.map (PlanarPiece.move S) ++ grid o S (wordAfter B w))
  | 0 => by simpa [grid] using refl _ w
  | S + 1 => by
    obtain ⟨f, f'⟩ := fits_grid o S B
    have h₁ : IsotopyMove (S + 1 + B)
        ((grid o S B).map (PlanarPiece.move 1) ++ (crossingRow o B ++ w))
        ((grid o S B).map (PlanarPiece.move 1) ++
          (w.map (PlanarPiece.move 1) ++ crossingRow o (wordAfter B w))) := by
      rw [show S + 1 + B = 1 + (S + B) by omega]
      refine append_left (f.move 1) ?_
      rw [f.wordAfter_move 1, f', show 1 + (S + B) = B + 1 + S by omega]
      exact (crossingRow_word o h).pad S
    have h₂ := ((grid_word h S).move 1).append (crossingRow o (wordAfter B w))
    have e : ∀ l : List PlanarPiece, (l.map (PlanarPiece.move S)).map (PlanarPiece.move 1) =
        l.map (PlanarPiece.move (S + 1)) := fun l => by simp [Function.comp_def, Nat.add_comm]
    rw [show 1 + (S + B) = S + 1 + B by omega, List.map_append, List.map_append, e] at h₂
    simpa [grid] using h₁.trans (by simpa using h₂)

/-- A crossed bundle in two parts. -/
theorem grid_add_right (B B' : ℕ) : ∀ A : ℕ,
    IsotopyMove (A + (B + B')) (grid o A (B + B'))
      (grid o A B ++ (grid o A B').map (PlanarPiece.move B))
  | 0 => by simpa [grid] using refl _ []
  | A + 1 => by
    obtain ⟨f, f'⟩ := fits_grid o A B
    obtain ⟨g, g'⟩ := fits_grid o A B'
    obtain ⟨s, s'⟩ := fits_crossingRow o B
    have h₁ := ((grid_add_right B B' A).move 1).append
      (crossingRow o B ++ (crossingRow o B').map (PlanarPiece.move B))
    have hI : IsotopyMove (1 + (A + (B + B')))
        ((grid o A B').map (PlanarPiece.move (B + 1)) ++ crossingRow o B)
        (crossingRow o B ++ (grid o A B').map (PlanarPiece.move (B + 1))) := by
      rw [show 1 + (A + (B + B')) = B + 1 + (A + B') by omega]
      simpa [s'] using (of_wordMove (WordMove.interchange s g)).symm
    have hf : Fits (1 + (A + (B + B'))) ((grid o A B).map (PlanarPiece.move 1)) := by
      simpa [Nat.add_assoc] using (f.pad B').move 1
    have hf' : wordAfter (1 + (A + (B + B'))) ((grid o A B).map (PlanarPiece.move 1)) =
        1 + (A + (B + B')) := by
      have := (f.pad B').wordAfter_move 1
      rw [f.wordAfter_pad B', f'] at this
      simpa [Nat.add_assoc] using this
    have h₂ := context ((crossingRow o B').map (PlanarPiece.move B)) hf hf' hI
    rw [show 1 + (A + (B + B')) = A + 1 + (B + B') by omega] at h₁ h₂
    rw [grid, grid, grid, crossingRow_add]
    simpa [List.map_map, Function.comp_def, Nat.add_comm 1, Nat.add_left_comm 1,
      Nat.add_assoc] using h₁.trans (by
        simpa [List.map_map, Function.comp_def, Nat.add_comm 1, Nat.add_left_comm 1,
          Nat.add_assoc] using h₂)

/-- A strand crosses and crosses back. -/
theorem crossingRow_grid : ∀ B : ℕ,
    IsotopyMove (B + 1) (crossingRow o B ++ grid (!o) B 1) []
  | 0 => by simpa [crossingRow, grid] using refl 1 []
  | B + 1 => by
    have hm := (crossingRow_grid B).move 1
    have h := cons (n := B + 2) (.cross 0 o) (by simp [place, ins])
      (by simpa [Nat.add_comm 1, PlanarPiece.after] using hm.append [.cross 0 (!o)])
    simpa [crossingRow, grid] using h.trans (r2 o (by omega))

/-- **The second move of cables**: crossing back is straight. -/
theorem grid_grid (B : ℕ) : ∀ A : ℕ,
    IsotopyMove (A + B) (grid o A B ++ grid (!o) B A) []
  | 0 => by simpa [grid, grid_zero_right] using refl _ []
  | A + 1 => by
    obtain ⟨f, f'⟩ := fits_grid o A B
    obtain ⟨s, s'⟩ := fits_crossingRow o B
    have h₁ := append_left (n := A + 1 + B) (u := grid o (A + 1) B) (fits_grid o (A + 1) B).1
      (by
        rw [(fits_grid o (A + 1) B).2, show A + 1 + B = B + (1 + A) by omega]
        simpa [Nat.add_comm A] using grid_add_right (!o) 1 A B)
    have h₂ := context ((grid (!o) B A).map (PlanarPiece.move 1))
      (n := 1 + (A + B)) (f.move 1)
      (show wordAfter _ _ = B + 1 + A by rw [f.wordAfter_move 1, f']; omega)
      ((crossingRow_grid o B).pad A)
    have h₃ := (grid_grid B A).move 1
    rw [show 1 + (A + B) = A + 1 + B by omega] at h₂ h₃
    have e : grid (!o) B (1 + A) = grid (!o) B (A + 1) := by rw [Nat.add_comm]
    rw [← e]
    exact h₁.trans (by simpa [grid] using h₂.trans (by simpa using h₃))

/-- **The third move of cables**: the first bundle over or under the two others. -/
theorem grid_r3 (o' : Bool) (A B C : ℕ) :
    IsotopyMove (A + B + C)
      (grid o A B ++ ((grid o A C).map (PlanarPiece.move B) ++ grid o' B C))
      ((grid o' B C).map (PlanarPiece.move A) ++
        (grid o A C ++ (grid o A B).map (PlanarPiece.move C))) := by
  obtain ⟨g, g'⟩ := fits_grid o' B C
  have h₁ := ((grid_add_right o B C A).symm).append (grid o' B C)
  have h₂ := grid_word o g A
  rw [g'] at h₂
  have h₃ := append_left (n := A + (B + C)) (g.move A) (by
    rw [g.wordAfter_move A, g', Nat.add_comm B C]
    exact grid_add_right o C B A)
  rw [Nat.add_assoc]
  simpa [Nat.add_comm C B] using (h₁.trans h₂).trans (by simpa [Nat.add_comm C B] using h₃)

/-- **Nested cups straighten with nested caps** on the right of their left legs. -/
theorem nested_zigzag : ∀ n : ℕ,
    IsotopyMove n (nestedCups n ++ (nestedCaps n).map (PlanarPiece.move n)) []
  | 0 => refl 0 []
  | n + 1 => by
    obtain ⟨f, f'⟩ := fits_nestedCups n
    have hI : IsotopyMove (1 + (n + 2))
        ((nestedCups n).map (PlanarPiece.move 1) ++ [.cap (2 * n + 1)])
        (.cap 1 :: (nestedCups n).map (PlanarPiece.move 1)) := by
      have h := ((of_wordMove (WordMove.interchange f (v := [.cap 0]) (m' := n + 2)
        ⟨by simp [place, ins], trivial⟩)).move 1)
      simpa [f', Nat.add_comm 1] using h
    have h₁ := context ((nestedCaps n).map (PlanarPiece.move (n + 1))) (n := n + 1)
      (u := [PlanarPiece.cup 0]) ⟨by simp [place, ins], trivial⟩
      (show _ = 1 + (n + 2) by simp [wordAfter, PlanarPiece.after]; omega) hI
    have h₂ := (of_wordMove (WordMove.zigzag (n := n + 1) (i := 1) (j := 0) (Or.inl rfl)
      (by omega) (by omega))).append
        ((nestedCups n).map (PlanarPiece.move 1) ++ (nestedCaps n).map (PlanarPiece.move (n + 1)))
    have h₃ := (nested_zigzag n).move 1
    rw [nestedCups, nestedCaps_succ]
    simp [Nat.add_comm 1, List.map_map, Function.comp_def] at h₃
    simp [Nat.two_mul, Nat.add_assoc, Nat.add_comm 1] at h₁ h₂ ⊢
    exact h₁.trans (h₂.trans h₃)

/-- **Nested cups straighten with nested caps** on the left of their right legs. -/
theorem nested_zigzag' : ∀ n : ℕ,
    IsotopyMove n ((nestedCups n).map (PlanarPiece.move n) ++ nestedCaps n) []
  | 0 => refl 0 []
  | n + 1 => by
    obtain ⟨f, f'⟩ := fits_nestedCups n
    have hI : IsotopyMove (n + 2 + 1)
        ((nestedCups n).map (PlanarPiece.move (n + 2)) ++ [.cap n])
        (.cap n :: (nestedCups n).map (PlanarPiece.move n)) := by
      have h := (of_wordMove (WordMove.interchange (w := [.cap n]) (m := n + 2)
        ⟨by simp [place, ins], trivial⟩ (v := nestedCups n) (m' := 1) (f.pad 1))).symm
      simpa [wordAfter, PlanarPiece.after] using h
    have h₁ := context (nestedCaps n) (n := n + 1) (u := [PlanarPiece.cup (n + 1)])
      ⟨by simp [place, ins], trivial⟩
      (show _ = n + 2 + 1 by simp [wordAfter, PlanarPiece.after]) hI
    have h₂ := (of_wordMove (WordMove.zigzag (n := n + 1) (i := n) (j := n + 1) (Or.inr rfl)
      (by omega) (by omega))).append ((nestedCups n).map (PlanarPiece.move n) ++ nestedCaps n)
    have h₃ := (nested_zigzag' n).pad 1
    rw [nestedCaps_succ]
    simp [nestedCups, List.map_map, Function.comp_def, Nat.add_assoc] at h₁ h₂ h₃ ⊢
    exact h₁.trans (h₂.trans h₃)

/-- **A bundle passes through nested caps.** -/
theorem grid_nestedCaps (A B : ℕ) :
    IsotopyMove (A + B + A) ((grid o B A).map (PlanarPiece.move A) ++ nestedCaps A)
      (grid (!o) A B ++ (nestedCaps A).map (PlanarPiece.move B)) := by
  obtain ⟨f, f'⟩ := fits_nestedCaps A
  obtain ⟨g, g'⟩ := fits_grid (!o) A B
  have h₁ : IsotopyMove (A + B + A) ([] ++ ((grid o B A).map (PlanarPiece.move A) ++ nestedCaps A))
      (grid (!o) A B ++ grid o B A ++
        ((grid o B A).map (PlanarPiece.move A) ++ nestedCaps A)) := by
    have h := ((grid_grid (!o) B A).pad A).symm.append
      ((grid o B A).map (PlanarPiece.move A) ++ nestedCaps A)
    rwa [Bool.not_not] at h
  have h₂ := append_left (n := A + B + A) (g.pad A) (by
    rw [g.wordAfter_pad A, g', show A + B + A = B + (A + A) by omega]
    exact ((grid_add_right o A A B).symm.append (nestedCaps A)).trans
      (by simpa [← Nat.two_mul, f', grid_zero_right] using
        grid_word o (B := 2 * A) f B))
  simpa using h₁.trans (by simpa using h₂)

/-- **A bundle passes through nested cups.** -/
theorem nestedCups_grid (A B : ℕ) :
    IsotopyMove B ((nestedCups A).map (PlanarPiece.move B) ++ grid o B A)
      (nestedCups A ++ (grid (!o) A B).map (PlanarPiece.move A)) := by
  obtain ⟨f, f'⟩ := fits_nestedCups A
  obtain ⟨g, g'⟩ := fits_grid o B A
  have hw := grid_word o f B
  rw [grid_zero_right, f', List.nil_append, Nat.add_zero] at hw
  have h₁ : IsotopyMove B (nestedCups A) ((nestedCups A).map (PlanarPiece.move B) ++
      (grid o B A ++ (grid o B A).map (PlanarPiece.move A))) := by
    refine hw.trans (append_left (n := B) (by simpa using f.move B) ?_)
    rw [show wordAfter B _ = B + 2 * A by simpa [f'] using f.wordAfter_move B, Nat.two_mul]
    exact grid_add_right o A A B
  have h₂ := append_left (n := B)
    (u := (nestedCups A).map (PlanarPiece.move B) ++ grid o B A)
    (fits_append.2 ⟨by simpa using f.move B, by
      rw [show wordAfter B _ = B + A + A by
        simpa [f', Nat.two_mul, Nat.add_assoc] using f.wordAfter_move B]
      exact g.pad A⟩) (w' := [])
    (by
      rw [wordAfter_append, show wordAfter B _ = B + A + A by
        simpa [f', Nat.two_mul, Nat.add_assoc] using f.wordAfter_move B, g.wordAfter_pad A, g',
        show B + A + A = A + (B + A) by omega]
      simpa using (grid_grid o A B).move A)
  have h₃ := h₁.append ((grid (!o) A B).map (PlanarPiece.move A))
  simpa using (h₃.trans (by simpa using h₂)).symm

end IsotopyMove

end FoamCat
