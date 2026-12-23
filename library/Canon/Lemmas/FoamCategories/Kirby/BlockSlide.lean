/-
The turnbacks above a cabled layer are moved below it.
-/
import Canon.Lemmas.FoamCategories.Kirby.TurnbackSlide

/-!
# Junctions slide through a cabled layer

A junction is one turnback at most for each point of its level.  Two junctions one above the
other combine point by point, and the junction above a cabled crossing, cup or cap becomes one
below it, the cable changing to the new multiplicities; for a cup or a cap the turnbacks at its
two legs stay with it.

## Main definitions

* `FoamCat.pairRow`: two junctions combined point by point.

## Main results

* `FoamCat.rowWord_pairRow`: combining two junctions.
* `FoamCat.crossing_slide`, `FoamCat.cup_slide`, `FoamCat.cap_slide`: the three kinds of layers.
* `FoamCat.map_ofLayer_cableLayer_cross`, `…_cup`, `…_cap`: cabled layers as words.
-/

open Diagram.Layered

namespace FoamCat

open PlanarPiece

variable {r : ℕ}

/-- The turnback at a point. -/
def slotWord (a : ℕ) (x : TangleStrand r) (A B : ℕ) : List PlanarPiece :=
  turnback (turnbackPlace a x A B) A B

/-- The multiplicities at the points allow turnbacks at the place `a`. -/
def IsTurnRow (a : ℕ) : List (TangleStrand r) → List ℕ → List ℕ → Prop
  | [], [], [] => True
  | _ :: w, A :: As, B :: Bs => IsTurnback a A B ∧ IsTurnRow a w As Bs
  | _, _, _ => False

/-- Two junctions, one above the other, point by point. -/
def pairRow (a : ℕ) : List (TangleStrand r) → List ℕ → List ℕ → List ℕ → List PlanarPiece
  | x :: w, A :: As, B :: Bs, C :: Cs =>
    slotWord a x A B ++ slotWord a x B C ++ (pairRow a w As Bs Cs).map (PlanarPiece.move C)
  | _, _, _, _ => []

variable {a : ℕ} {x y : TangleStrand r} {A B C : ℕ}

theorem IsTurnback.turnbackPlace (h : IsTurnback a A B) (x : TangleStrand r) :
    IsTurnback (turnbackPlace a x A B) A B := by
  unfold FoamCat.turnbackPlace
  rcases h with e | ⟨e, h⟩ | ⟨e, h⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl ⟨e, by split <;> omega⟩)
  · exact Or.inr (Or.inr ⟨e, by split <;> omega⟩)

theorem IsTurnback.fits_slotWord (h : IsTurnback a A B) (x : TangleStrand r) :
    Fits A (slotWord a x A B) ∧ wordAfter A (slotWord a x A B) = B :=
  (h.turnbackPlace x).fits

/-- The turnback of an upward strand is at the place `a`. -/
theorem IsTurnback.slotWord_up (h : IsTurnback a A B) (hx : x.2 = true) :
    slotWord a x A B = turnback a A B := by
  rcases h with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [slotWord, turnback, turnback]
    simp
  · rw [slotWord, FoamCat.turnbackPlace, if_pos hx, min_eq_left (by omega)]
  · rw [slotWord, FoamCat.turnbackPlace, if_pos hx, min_eq_left (by omega)]

theorem junctionWord_move (a c : ℕ) : ∀ (R : List (TangleStrand r × ℕ × ℕ)) (off : ℕ),
    junctionWord a (c + off) R = (junctionWord a off R).map (PlanarPiece.move c)
  | [], _ => rfl
  | (x, A, B) :: R, off => by
    simp only [junctionWord, List.map_append, Nat.add_assoc, junctionWord_move a c R (off + B)]
    split_ifs <;> simp

theorem rowWord_cons (a : ℕ) (x : TangleStrand r) (w : List (TangleStrand r)) (A B : ℕ)
    (As Bs : List ℕ) : rowWord a (x :: w) (A :: As) (B :: Bs) =
      slotWord a x A B ++ (rowWord a w As Bs).map (PlanarPiece.move B) := by
  simp only [rowWord, List.zip_cons_cons, junctionWord, slotWord, turnback, turnbackPlace,
    ← junctionWord_move, Nat.zero_add, Nat.add_zero]

theorem fits_rowWord : ∀ {w : List (TangleStrand r)} {As Bs : List ℕ}, IsTurnRow a w As Bs →
    Fits As.sum (rowWord a w As Bs) ∧ wordAfter As.sum (rowWord a w As Bs) = Bs.sum
  | [], [], [], _ => ⟨trivial, rfl⟩
  | x :: w, A :: As, B :: Bs, h => by
    obtain ⟨f, f'⟩ := h.1.fits_slotWord x
    obtain ⟨g, g'⟩ := fits_rowWord h.2
    rw [rowWord_cons, List.sum_cons, List.sum_cons, fits_append, wordAfter_append,
      f.wordAfter_pad, f', g.wordAfter_move, g']
    exact ⟨⟨f.pad _, g.move _⟩, rfl⟩
  | [], _ :: _, _, h => h.elim
  | [], [], _ :: _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, [], h => h.elim

theorem IsTurnRow.length_eq : ∀ {w : List (TangleStrand r)} {As Bs : List ℕ}, IsTurnRow a w As Bs →
    As.length = w.length ∧ Bs.length = w.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, h => by simp [h.2.length_eq]
  | [], _ :: _, _, h => h.elim
  | [], [], _ :: _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, [], h => h.elim

theorem rowWord_append : ∀ {w : List (TangleStrand r)} {As Bs : List ℕ}, IsTurnRow a w As Bs →
    ∀ (w' : List (TangleStrand r)) (As' Bs' : List ℕ),
      rowWord a (w ++ w') (As ++ As') (Bs ++ Bs') =
        rowWord a w As Bs ++ (rowWord a w' As' Bs').map (PlanarPiece.move Bs.sum)
  | [], [], [], _, _, _, _ => by simp [rowWord, junctionWord]
  | x :: w, A :: As, B :: Bs, h, w', As', Bs' => by
    simp [rowWord_cons, rowWord_append h.2 w' As' Bs']
  | [], _ :: _, _, h, _, _, _ => h.elim
  | [], [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], _, h, _, _, _ => h.elim
  | _ :: _, _ :: _, [], h, _, _, _ => h.elim

theorem IsTurnRow.append : ∀ {w : List (TangleStrand r)} {As Bs : List ℕ}, IsTurnRow a w As Bs →
    ∀ {w' : List (TangleStrand r)} {As' Bs' : List ℕ}, IsTurnRow a w' As' Bs' →
      IsTurnRow a (w ++ w') (As ++ As') (Bs ++ Bs')
  | [], [], [], _, _, _, _, h' => h'
  | _ :: _, _ :: _, _ :: _, h, _, _, _, h' => ⟨h.1, h.2.append h'⟩
  | [], _ :: _, _, h, _, _, _, _ => h.elim
  | [], [], _ :: _, h, _, _, _, _ => h.elim
  | _ :: _, [], _, h, _, _, _, _ => h.elim
  | _ :: _, _ :: _, [], h, _, _, _, _ => h.elim

theorem IsTurnRow.cons (h : IsTurnback a A B) {w : List (TangleStrand r)} {As Bs : List ℕ}
    (h' : IsTurnRow a w As Bs) : IsTurnRow a (x :: w) (A :: As) (B :: Bs) :=
  ⟨h, h'⟩

/-- **Two junctions combine point by point.** -/
theorem rowWord_pairRow : ∀ {w : List (TangleStrand r)} {As Bs Cs : List ℕ},
    IsTurnRow a w As Bs → IsTurnRow a w Bs Cs →
    WordMove As.sum (rowWord a w As Bs ++ rowWord a w Bs Cs) (pairRow a w As Bs Cs)
  | [], [], [], [], _, _ => by simpa [rowWord, junctionWord, pairRow] using WordMove.refl _ _
  | x :: w, A :: As, B :: Bs, C :: Cs, h, h' => by
    obtain ⟨fA, fA'⟩ := h.1.fits_slotWord x
    obtain ⟨fB, fB'⟩ := h'.1.fits_slotWord x
    obtain ⟨g, g'⟩ := fits_rowWord h.2
    have e := WordMove.interchange fB g
    rw [fB'] at e
    have h₁ : WordMove (A + As.sum) (slotWord a x A B ++
        ((rowWord a w As Bs).map (PlanarPiece.move B) ++ slotWord a x B C) ++
          (rowWord a w Bs Cs).map (PlanarPiece.move C))
        (slotWord a x A B ++ (slotWord a x B C ++ (rowWord a w As Bs).map (PlanarPiece.move C)) ++
          (rowWord a w Bs Cs).map (PlanarPiece.move C)) := by
      refine WordMove.context _ (fA.pad _) ?_
      rw [fA.wordAfter_pad, fA']
      exact e.symm
    have h₂ : WordMove (A + As.sum) (slotWord a x A B ++ slotWord a x B C ++
        (rowWord a w As Bs ++ rowWord a w Bs Cs).map (PlanarPiece.move C))
        (slotWord a x A B ++ slotWord a x B C ++
          (pairRow a w As Bs Cs).map (PlanarPiece.move C)) := by
      have f₂ : Fits A (slotWord a x A B ++ slotWord a x B C) :=
        fits_append.2 ⟨fA, by rw [fA']; exact fB⟩
      refine WordMove.append_left (f₂.pad _) ?_
      rw [f₂.wordAfter_pad, wordAfter_append, fA', fB']
      exact (rowWord_pairRow h.2 h'.2).move C
    simp only [rowWord_cons, pairRow, List.sum_cons, List.map_append, List.append_assoc] at h₁ h₂ ⊢
    exact h₁.trans h₂
  | [], _ :: _, _, _, h, _ => h.elim
  | [], [], _ :: _, _, h, _ => h.elim
  | [], [], [], _ :: _, _, h => h.elim
  | _ :: _, [], _, _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, _ :: _, [], _, h => h.elim

/-! ### Sliding past the middle of a level -/

/-- A word in the middle passes words on its two sides, after turning a word on top of it into
one below. -/
theorem slide_middle {p p' q m m₁ m₂ : ℕ} {u v W W' T T' : List PlanarPiece}
    (hu : Fits p u) (hu' : wordAfter p u = p') (hv : Fits q v)
    (hW : Fits m W) (hT : Fits m T') (hT' : wordAfter m T' = m₂) (hW' : Fits m₂ W')
    (hm : wordAfter m₂ W' = m₁) (h : WordMove m (W ++ T) (T' ++ W')) :
    WordMove (p + m + q)
      (W.map (PlanarPiece.move p) ++
        (u ++ (T ++ v.map (PlanarPiece.move m₁)).map (PlanarPiece.move p')))
      (u ++ (T' ++ v.map (PlanarPiece.move m₂)).map (PlanarPiece.move p') ++
        W'.map (PlanarPiece.move p')) := by
  have e₁ : WordMove (p + m + q) (W.map (PlanarPiece.move p) ++ u)
      (u ++ W.map (PlanarPiece.move p')) :=
    (hu' ▸ (WordMove.interchange hu hW).symm).pad q
  have h₁ := e₁.append ((T ++ v.map (PlanarPiece.move m₁)).map (PlanarPiece.move p'))
  rw [List.append_assoc, List.append_assoc] at h₁
  refine h₁.trans ?_
  rw [List.append_assoc]
  refine WordMove.append_left ((hu.pad m).pad q) ?_
  rw [(hu.pad m).wordAfter_pad, hu.wordAfter_pad, hu', Nat.add_assoc,
    ← List.map_append, ← List.map_append]
  refine WordMove.move p' ?_
  rw [List.append_assoc]
  have hA : WordMove (m + q) (W ++ (T ++ v.map (PlanarPiece.move m₁)))
      (T' ++ (W' ++ v.map (PlanarPiece.move m₁))) := by
    simpa [List.append_assoc] using (h.pad q).append (v.map (PlanarPiece.move m₁))
  refine hA.trans (WordMove.append_left (hT.pad q) ?_)
  rw [hT.wordAfter_pad, hT', ← hm]
  exact WordMove.interchange hW' hv

/-- A word below the middle passes words on its two sides. -/
theorem slide_middle_top {p p' q m m₁ : ℕ} {u v W T : List PlanarPiece} (hu : Fits p u)
    (hu' : wordAfter p u = p') (hv : Fits q v) (hT : Fits m T)
    (hT' : wordAfter m T = m₁) (hW : Fits m₁ W) (hW' : wordAfter m₁ W = 0) :
    WordMove (p + m + q)
      ((u ++ (T ++ v.map (PlanarPiece.move m₁)).map (PlanarPiece.move p')) ++
        W.map (PlanarPiece.move p'))
      ((T ++ W).map (PlanarPiece.move p) ++ (u ++ v.map (PlanarPiece.move p'))) := by
  have h₁ : WordMove (m + q) (T ++ (v.map (PlanarPiece.move m₁) ++ W)) (T ++ (W ++ v)) := by
    refine WordMove.append_left (hT.pad q) ?_
    rw [hT.wordAfter_pad, hT']
    simpa [hW'] using (WordMove.interchange hW hv).symm
  have hTW : Fits m (T ++ W) := fits_append.2 ⟨hT, by rwa [hT']⟩
  have h₂ : WordMove (p + m + q) (u ++ (T ++ W).map (PlanarPiece.move p'))
      ((T ++ W).map (PlanarPiece.move p) ++ u) :=
    (hu' ▸ WordMove.interchange hu hTW).pad q
  have h₃ : WordMove (p + m + q)
      (u ++ (T ++ (v.map (PlanarPiece.move m₁) ++ W)).map (PlanarPiece.move p'))
      (u ++ (T ++ (W ++ v)).map (PlanarPiece.move p')) := by
    refine WordMove.append_left ((hu.pad m).pad q) ?_
    rw [(hu.pad m).wordAfter_pad, hu.wordAfter_pad, hu', Nat.add_assoc]
    exact h₁.move p'
  have h₄ := h₂.append (v.map (PlanarPiece.move p'))
  simp only [List.map_append, List.append_assoc] at h₃ h₄ ⊢
  exact h₃.trans h₄

variable {pw qw : List (TangleStrand r)} {P P' Q Q' : List ℕ}

/-- The two turnbacks above a grid go below it. -/
theorem grid_rowWord (o : Bool) {α α' β β' : ℕ} (hα : IsTurnback a α α')
    (hβ : IsTurnback a β β') (x y : TangleStrand r) :
    WordMove (α + β) (grid o α β ++ rowWord a [y, x] [β, α] [β', α'])
      (rowWord a [x, y] [α, β] [α', β'] ++ grid o α' β') := by
  obtain ⟨fx, fx'⟩ := hα.fits_slotWord x
  obtain ⟨fy, fy'⟩ := hβ.fits_slotWord y
  simp only [rowWord_cons, slotWord, map_move_turnback, show rowWord a ([] : List (TangleStrand r))
    [] [] = [] from rfl, List.map_nil, List.append_nil]
  have h₁ := (grid_turnback_right o (hβ.turnbackPlace y) α).append
    (turnback (β' + turnbackPlace a x α α') α α')
  have h₂ : WordMove (α + β)
      (turnback (α + turnbackPlace a y β β') β β' ++
        (grid o α β' ++ turnback (β' + turnbackPlace a x α α') α α'))
      (turnback (α + turnbackPlace a y β β') β β' ++
        (turnback (turnbackPlace a x α α') α α' ++ grid o α' β')) := by
    obtain ⟨f, f'⟩ := fits_turnback_aux hβ y α
    refine WordMove.append_left f ?_
    rw [f']
    exact grid_turnback_left o (hα.turnbackPlace x) β'
  have h₃ := (WordMove.interchange fx fy).symm.append (grid o α' β')
  rw [slotWord, slotWord, map_move_turnback, map_move_turnback, ← slotWord, fx'] at h₃
  simp only [slotWord, List.append_assoc] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)
where
  /-- A turnback to the right of `α` strands. -/
  fits_turnback_aux {a β β' : ℕ} (hβ : IsTurnback a β β') (y : TangleStrand r) (α : ℕ) :
      Fits (α + β) (turnback (α + FoamCat.turnbackPlace a y β β') β β') ∧
        wordAfter (α + β) (turnback (α + FoamCat.turnbackPlace a y β β') β β') = α + β' := by
    obtain ⟨f, f'⟩ := hβ.fits_slotWord y
    rw [← map_move_turnback]
    exact ⟨f.move α, (f.wordAfter_move α).trans (congrArg (α + ·) f')⟩

/-- **The junction above a cabled crossing goes below it.** -/
theorem crossing_slide (o : Bool) {α α' β β' : ℕ} (hP : IsTurnRow a pw P P')
    (hQ : IsTurnRow a qw Q Q') (hα : IsTurnback a α α') (hβ : IsTurnback a β β')
    (x y : TangleStrand r) :
    WordMove (P.sum + (α + β) + Q.sum)
      ((grid o α β).map (PlanarPiece.move P.sum) ++
        rowWord a (pw ++ [y, x] ++ qw) (P ++ [β, α] ++ Q) (P' ++ [β', α'] ++ Q'))
      (rowWord a (pw ++ [x, y] ++ qw) (P ++ [α, β] ++ Q) (P' ++ [α', β'] ++ Q') ++
        (grid o α' β').map (PlanarPiece.move P'.sum)) := by
  have h₁ : IsTurnRow a [y, x] [β, α] [β', α'] := ⟨hβ, hα, trivial⟩
  have h₂ : IsTurnRow a [x, y] [α, β] [α', β'] := ⟨hα, hβ, trivial⟩
  rw [List.append_assoc pw, List.append_assoc P, List.append_assoc P', rowWord_append hP,
    rowWord_append h₁, List.append_assoc pw, List.append_assoc P, List.append_assoc P',
    rowWord_append hP, rowWord_append h₂]
  have hm : [α, β].sum = α + β := by simp
  have hm' : [β', α'].sum = α' + β' := by simp [Nat.add_comm]
  have hm'' : [α', β'].sum = α' + β' := by simp
  rw [hm', hm'']
  exact slide_middle (fits_rowWord hP).1 (fits_rowWord hP).2 (fits_rowWord hQ).1
    (fits_grid o α β).1 (hm ▸ (fits_rowWord h₂).1) (hm ▸ hm'' ▸ (fits_rowWord h₂).2)
    (fits_grid o α' β').1 (fits_grid o α' β').2 (grid_rowWord o hα hβ x y)

/-- **The junction above cabled cups goes below them**, but for the turnbacks on their legs. -/
theorem cup_slide {μ L R : ℕ} (hP : IsTurnRow a pw P P') (hQ : IsTurnRow a qw Q Q')
    (hL : IsTurnback a μ L) (hR : IsTurnback a μ R) (x x' : TangleStrand r) :
    WordMove (P.sum + Q.sum)
      ((nestedCups μ).map (PlanarPiece.move P.sum) ++
        rowWord a (pw ++ [x, x'] ++ qw) (P ++ [μ, μ] ++ Q) (P' ++ [L, R] ++ Q'))
      (rowWord a (pw ++ qw) (P ++ Q) (P' ++ Q') ++
        (nestedCups μ ++ rowWord a [x, x'] [μ, μ] [L, R]).map (PlanarPiece.move P'.sum)) := by
  have h₁ : IsTurnRow a [x, x'] [μ, μ] [L, R] := ⟨hL, hR, trivial⟩
  obtain ⟨f, f'⟩ := fits_nestedCups μ
  obtain ⟨g, g'⟩ := fits_rowWord h₁
  have hm : [μ, μ].sum = 2 * μ := by simp [Nat.two_mul]
  rw [List.append_assoc pw, List.append_assoc P, List.append_assoc P', rowWord_append hP,
    rowWord_append h₁, rowWord_append hP]
  have hf : Fits 0 (nestedCups μ ++ rowWord a [x, x'] [μ, μ] [L, R]) :=
    fits_append.2 ⟨f, by rw [f', ← hm]; exact g⟩
  have hf' : wordAfter 0 (nestedCups μ ++ rowWord a [x, x'] [μ, μ] [L, R]) = [L, R].sum := by
    rw [wordAfter_append, f', ← hm, g']
  simpa using slide_middle (T' := []) (fits_rowWord hP).1 (fits_rowWord hP).2 (fits_rowWord hQ).1
    f (m₂ := 0) trivial rfl hf hf' (WordMove.refl _ _)

/-- **The junction below cabled caps stays below them**, but for the turnbacks on their legs. -/
theorem cap_slide {μ L R : ℕ} (hP : IsTurnRow a pw P P') (hQ : IsTurnRow a qw Q Q')
    (hL : IsTurnback a L μ) (hR : IsTurnback a R μ) (x x' : TangleStrand r) :
    WordMove (P.sum + (L + R) + Q.sum)
      (rowWord a (pw ++ [x, x'] ++ qw) (P ++ [L, R] ++ Q) (P' ++ [μ, μ] ++ Q') ++
        (nestedCaps μ).map (PlanarPiece.move P'.sum))
      ((rowWord a [x, x'] [L, R] [μ, μ] ++ nestedCaps μ).map (PlanarPiece.move P.sum) ++
        rowWord a (pw ++ qw) (P ++ Q) (P' ++ Q')) := by
  have h₁ : IsTurnRow a [x, x'] [L, R] [μ, μ] := ⟨hL, hR, trivial⟩
  have hm : [L, R].sum = L + R := by simp
  have hm' : [μ, μ].sum = 2 * μ := by simp [Nat.two_mul]
  rw [List.append_assoc pw, List.append_assoc P, List.append_assoc P', rowWord_append hP,
    rowWord_append h₁, rowWord_append hP, hm']
  exact slide_middle_top (fits_rowWord hP).1 (fits_rowWord hP).2 (fits_rowWord hQ).1
    (hm ▸ (fits_rowWord h₁).1) (hm ▸ hm' ▸ (fits_rowWord h₁).2)
    (fits_nestedCaps μ).1 (fits_nestedCaps μ).2

/-! ### Cabled layers -/

theorem nestedCups_eq : ∀ n : ℕ, nestedCups n = (List.range n).map PlanarPiece.cup
  | 0 => rfl
  | n + 1 => by
    rw [nestedCups, nestedCups_eq n, List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def, Nat.add_comm 1]

theorem nestedCaps_eq : ∀ n : ℕ,
    nestedCaps n = (List.range n).map fun j => PlanarPiece.cap (n - 1 - j)
  | 0 => rfl
  | n + 1 => by
    rw [nestedCaps, nestedCaps_eq n, List.range_succ]
    simp only [List.map_map, List.map_append, List.map_cons, List.map_nil, Nat.add_sub_cancel,
      Nat.sub_self]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.1 hj
    simp only [Function.comp_apply, move_cap]
    congr 1
    omega

/-- The strands to the left of a piece in a cabled layer. -/
abbrev leftCount (e : ℕ → List (TangleStrand r)) (p : ℕ) : ℕ :=
  ((List.range p).map fun s => (e s).length).sum

variable (e : ℕ → List (TangleStrand r)) (p q : List (TangleStrand r))

theorem map_ofLayer_cableLayer_cup (x : TangleStrand r) :
    (cableLayer e (p, .inr (.inr (.inl x)), q)).map PlanarPiece.ofLayer =
      (nestedCups (e p.length).length).map (PlanarPiece.move (leftCount e p.length)) := by
  refine List.ext_getElem (by simp [cableLayer, nestedCups_eq]) fun j h h' => ?_
  simp only [cableLayer, List.length_map, List.length_mapIdx] at h
  simp [cableLayer, nestedCups_eq, PlanarPiece.ofLayer, Piece.cup, List.length_flatMap,
    Nat.min_eq_left h.le]

theorem map_ofLayer_cableLayer_cap (x : TangleStrand r) :
    (cableLayer e (p, .inr (.inl x), q)).map PlanarPiece.ofLayer =
      (nestedCaps (e p.length).length).map (PlanarPiece.move (leftCount e p.length)) := by
  refine List.ext_getElem (by simp [cableLayer, nestedCaps_eq]) fun j h h' => ?_
  simp only [cableLayer, List.length_map, List.length_mapIdx] at h
  simp [cableLayer, nestedCaps_eq, PlanarPiece.ofLayer, Piece.cap, List.length_flatMap]
  omega

theorem map_ofLayer_pass (z : TangleStrand r) (o : Bool) (c : ℕ)
    (u v : List (TangleStrand r)) : ∀ (d : List (TangleStrand r)) (X : List (TangleStrand r)),
    u.length = c → ((Layer.pass (N := PEmpty.{1}) z o d X).map (Layer.whisker u v)).map
      PlanarPiece.ofLayer = (crossingRow o X.length).map (PlanarPiece.move (c + d.length))
  | _, [], _ => rfl
  | d, y :: X, hu => by
    have ih := map_ofLayer_pass z o c u v (d ++ [y]) X hu
    simp only [Layer.pass, List.map_cons, List.length_cons, crossingRow, move_cross, List.map_map,
      List.cons.injEq] at ih ⊢
    refine ⟨by simp [PlanarPiece.ofLayer, Layer.whisker, Piece.cross, hu], ih.trans ?_⟩
    simp [Nat.add_assoc]

theorem map_ofLayer_rows (o : Bool) (Y v u : List (TangleStrand r)) :
    ∀ X : List (TangleStrand r),
    ((X.mapIdx fun j z => (Layer.pass (N := PEmpty.{1}) z o [] Y).map
        (Layer.whisker (u ++ X.take j) (X.drop (j + 1) ++ v))).reverse.flatten).map
      PlanarPiece.ofLayer = (grid o X.length Y.length).map (PlanarPiece.move u.length) := by
  intro X
  induction X generalizing u with
  | nil => rfl
  | cons x X ih =>
    have ih' := ih (u ++ [x])
    simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_cons,
      List.length_nil, Nat.zero_add] at ih'
    simp only [List.mapIdx_cons, List.reverse_cons, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.map_append, List.length_cons, grid,
      List.take_zero, List.drop_succ_cons, List.drop_zero, List.take_succ_cons]
    rw [map_ofLayer_pass x o u.length u (X ++ v) [] Y rfl, ih']
    simp

theorem map_ofLayer_cableLayer_cross (x y : TangleStrand r) (o : Bool) :
    (cableLayer e (p, .inr (.inr (.inr (x, y, o))), q)).map PlanarPiece.ofLayer =
      (grid o (e p.length).length (e (p.length + 1)).length).map
        (PlanarPiece.move (leftCount e p.length)) := by
  have h := map_ofLayer_rows o (e (p.length + 1))
    ((List.range q.length).flatMap fun i => e (p.length + 2 + i))
    ((List.range p.length).flatMap e) (e p.length)
  rw [List.length_flatMap] at h
  exact h

end FoamCat
