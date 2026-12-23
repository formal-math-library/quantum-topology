/-
Planar words side by side, one for each point of a level.
-/
import Canon.Lemmas.FoamCategories.Kirby.BlockForms

/-!
# Words side by side

A level of a cable has one bundle of parallels at each of its points, and a crossingless word on
each bundle gives a word on the level.  Such words stack bundle by bundle, follow the moves of
their bundles, and close no circle when no bundle does.  A junction is the case of at most one
turnback on each bundle, and a word of several turnbacks splits into junctions one above another.

## Main definitions

* `FoamCat.sideWord`: words side by side.
* `FoamCat.stackPieces`: stacking bundle by bundle.

## Main results

* `FoamCat.sideWord_stack`: stacking.
* `FoamCat.sideWord_congr`: moves bundle by bundle.
* `FoamCat.isCapsCups_sideWord`: no circle.
* `FoamCat.rowWord_eq_sideWord`: junctions.
-/

open Diagram.Layered

namespace FoamCat

open PlanarPiece

/-- Words side by side, each with the number of its strands below. -/
def sideWord : List (ℕ × List PlanarPiece) → List PlanarPiece
  | [] => []
  | (n, w) :: l => w ++ (sideWord l).map (PlanarPiece.move (wordAfter n w))

/-- The numbers of strands below the words. -/
abbrev sideBottoms (l : List (ℕ × List PlanarPiece)) : List ℕ := l.map Prod.fst

/-- The numbers of strands above the words. -/
abbrev sideTops (l : List (ℕ × List PlanarPiece)) : List ℕ := l.map fun p => wordAfter p.1 p.2

/-- Every word has room. -/
abbrev IsSide (l : List (ℕ × List PlanarPiece)) : Prop := ∀ p ∈ l, Fits p.1 p.2

/-- The words of `l'` on those of `l`, bundle by bundle. -/
def stackPieces (l l' : List (ℕ × List PlanarPiece)) : List (ℕ × List PlanarPiece) :=
  List.zipWith (fun p p' => (p.1, p.2 ++ p'.2)) l l'

variable {l l' : List (ℕ × List PlanarPiece)}

theorem fits_sideWord : ∀ {l : List (ℕ × List PlanarPiece)}, IsSide l →
    Fits (sideBottoms l).sum (sideWord l) ∧
      wordAfter (sideBottoms l).sum (sideWord l) = (sideTops l).sum
  | [], _ => ⟨trivial, rfl⟩
  | (n, w) :: l, h => by
    obtain ⟨g, g'⟩ := fits_sideWord fun p hp => h p (List.mem_cons_of_mem _ hp)
    have f : Fits n w := h (n, w) List.mem_cons_self
    simp only [sideWord, sideBottoms, sideTops, List.map_cons, List.sum_cons] at g g' ⊢
    rw [fits_append, wordAfter_append, f.wordAfter_pad, g.wordAfter_move, g']
    exact ⟨⟨f.pad _, g.move _⟩, rfl⟩

theorem wordCrossings_sideWord : ∀ {l : List (ℕ × List PlanarPiece)},
    (∀ p ∈ l, wordCrossings p.2 = 0) → wordCrossings (sideWord l) = 0
  | [], _ => rfl
  | (n, w) :: l, h => by
    rw [sideWord, wordCrossings_append, wordCrossings_move,
      wordCrossings_sideWord fun p hp => h p (List.mem_cons_of_mem _ hp),
      show wordCrossings w = 0 from h (n, w) List.mem_cons_self]

/-- Words side by side, in two parts. -/
theorem sideWord_append : ∀ l l' : List (ℕ × List PlanarPiece),
    sideWord (l ++ l') = sideWord l ++ (sideWord l').map (PlanarPiece.move (sideTops l).sum)
  | [], l' => by simp [sideWord]
  | (n, w) :: l, l' => by
    simp [sideWord, sideTops, sideWord_append l l', Function.comp_def]

/-- Bundles without words are straight. -/
theorem sideWord_straight : ∀ M : List ℕ, sideWord (M.map fun n => (n, [])) = []
  | [] => rfl
  | n :: M => by simp [sideWord, sideWord_straight M]

theorem isSide_stack : ∀ {l l' : List (ℕ × List PlanarPiece)}, IsSide l → IsSide l' →
    sideBottoms l' = sideTops l → IsSide (stackPieces l l')
  | [], _, _, _, _ => by simp [stackPieces]
  | _ :: _, [], _, _, _ => by simp [stackPieces]
  | (n, w) :: l, (n', w') :: l', h, h', e => by
    simp only [sideBottoms, sideTops, List.map_cons, List.cons.injEq] at e
    intro p hp
    simp only [stackPieces, List.zipWith_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact fits_append.2 ⟨h (n, w) List.mem_cons_self, e.1 ▸ h' (n', w') List.mem_cons_self⟩
    · exact isSide_stack (fun q hq => h q (List.mem_cons_of_mem _ hq))
        (fun q hq => h' q (List.mem_cons_of_mem _ hq)) e.2 p hp

theorem sideBottoms_stack : ∀ {l l' : List (ℕ × List PlanarPiece)},
    sideBottoms l' = sideTops l →
      sideBottoms (stackPieces l l') = sideBottoms l ∧ sideTops (stackPieces l l') = sideTops l'
  | [], [], _ => ⟨rfl, rfl⟩
  | [], _ :: _, e => by simp [sideBottoms, sideTops] at e
  | _ :: _, [], e => by simp [sideBottoms, sideTops] at e
  | (n, w) :: l, (n', w') :: l', e => by
    simp only [sideBottoms, sideTops, List.map_cons, List.cons.injEq] at e
    obtain ⟨h₁, h₂⟩ := sideBottoms_stack (l := l) (l' := l') e.2
    simp only [sideBottoms, sideTops, stackPieces] at h₁ h₂
    simp [sideBottoms, sideTops, stackPieces, h₁, h₂, wordAfter_append, e.1]

/-- **Words side by side stack bundle by bundle.** -/
theorem sideWord_stack : ∀ {l l' : List (ℕ × List PlanarPiece)}, IsSide l → IsSide l' →
    sideBottoms l' = sideTops l →
      WordMove (sideBottoms l).sum (sideWord l ++ sideWord l') (sideWord (stackPieces l l'))
  | [], [], _, _, _ => by simpa [sideWord, stackPieces] using WordMove.refl _ _
  | [], _ :: _, _, _, e => by simp [sideBottoms, sideTops] at e
  | _ :: _, [], _, _, e => by simp [sideBottoms, sideTops] at e
  | (n, w) :: l, (n', w') :: l', h, h', e => by
    have hl : IsSide l := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hl' : IsSide l' := fun q hq => h' q (List.mem_cons_of_mem _ hq)
    simp only [sideBottoms, sideTops, List.map_cons, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain ⟨g, g'⟩ := fits_sideWord hl
    have f : Fits n w := h (n, w) List.mem_cons_self
    have f' : Fits (wordAfter n w) w' := h' (_, w') List.mem_cons_self
    have ih := sideWord_stack hl hl' e
    simp only [sideBottoms, sideTops] at g g' ih
    have e₁ := WordMove.interchange f' g
    simp only [sideWord, stackPieces, List.zipWith_cons_cons, sideBottoms, List.map_cons,
      List.sum_cons, wordAfter_append, List.append_assoc]
    refine WordMove.append_left (f.pad _) ?_
    rw [f.wordAfter_pad, ← List.append_assoc]
    refine (e₁.symm.append _).trans ?_
    rw [List.append_assoc]
    refine WordMove.append_left (f'.pad _) ?_
    rw [f'.wordAfter_pad, ← List.map_append]
    exact ih.move _

/-- The bundles have the same numbers of strands below and words that are equal up to moves. -/
abbrev SideMove (l l' : List (ℕ × List PlanarPiece)) : Prop :=
  List.Forall₂ (fun p p' => p'.1 = p.1 ∧ WordMove p.1 p.2 p'.2) l l'

theorem SideMove.tops_eq (h : SideMove l l') :
    sideBottoms l' = sideBottoms l ∧ sideTops l' = sideTops l := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | @cons p p' l l' h _ ih =>
    obtain ⟨h₁, h₂⟩ := h
    simp only [sideBottoms, sideTops] at ih
    simp [sideBottoms, sideTops, ih.1, ih.2, h₁, h₂.wordAfter_eq]

/-- **Moves bundle by bundle.** -/
theorem sideWord_congr : ∀ {l l' : List (ℕ × List PlanarPiece)}, IsSide l' → SideMove l l' →
    WordMove (sideBottoms l).sum (sideWord l) (sideWord l')
  | [], [], _, _ => WordMove.refl _ _
  | (n, w) :: l, (n', w') :: l', h, .cons ⟨e, hw⟩ hs => by
    obtain rfl : n' = n := e
    have f : Fits n' w' := h (n', w') List.mem_cons_self
    simp only [sideWord, sideBottoms, List.map_cons, List.sum_cons]
    refine ((hw.pad _).append _).trans ?_
    rw [hw.wordAfter_eq]
    refine WordMove.append_left (f.pad _) ?_
    rw [f.wordAfter_pad, hw.wordAfter_eq]
    exact (sideWord_congr (fun q hq => h q (List.mem_cons_of_mem _ hq)) hs).move _

/-- **No circle side by side.** -/
theorem isCapsCups_sideWord : ∀ {l : List (ℕ × List PlanarPiece)},
    (∀ p ∈ l, IsCapsCups p.1 p.2) → IsCapsCups (sideBottoms l).sum (sideWord l)
  | [], _ => isCapsCups_nil 0
  | (n, w) :: l, h => by
    simp only [sideWord, sideBottoms, List.map_cons, List.sum_cons]
    exact (h (n, w) List.mem_cons_self).beside
      (isCapsCups_sideWord fun p hp => h p (List.mem_cons_of_mem _ hp)) rfl

/-! ### Junctions -/

variable {r a : ℕ}

/-- The bundles of a junction. -/
def rowPieces (a : ℕ) (w : List (TangleStrand r)) (A B : List ℕ) :
    List (ℕ × List PlanarPiece) :=
  (w.zip (A.zip B)).map fun z => (z.2.1, slotWord a z.1 z.2.1 z.2.2)

theorem rowPieces_spec : ∀ {w : List (TangleStrand r)} {A B : List ℕ}, IsTurnRow a w A B →
    IsSide (rowPieces a w A B) ∧ sideBottoms (rowPieces a w A B) = A ∧
      sideTops (rowPieces a w A B) = B
  | [], [], [], _ => by simp [rowPieces, sideBottoms, sideTops]
  | x :: w, A :: As, B :: Bs, h => by
    obtain ⟨f, f'⟩ := h.1.fits_slotWord x
    obtain ⟨g, g₁, g₂⟩ := rowPieces_spec h.2
    simp only [rowPieces, sideBottoms, sideTops] at g g₁ g₂
    refine ⟨?_, by simp [rowPieces, sideBottoms, g₁], by simp [rowPieces, sideTops, g₂, f']⟩
    intro p hp
    simp only [rowPieces, List.zip_cons_cons, List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    exacts [f, g p hp]
  | [], _ :: _, _, h => h.elim
  | [], [], _ :: _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, [], h => h.elim

/-- **A junction is words side by side.** -/
theorem rowWord_eq_sideWord : ∀ {w : List (TangleStrand r)} {A B : List ℕ}, IsTurnRow a w A B →
    rowWord a w A B = sideWord (rowPieces a w A B)
  | [], [], [], _ => rfl
  | x :: w, A :: As, B :: Bs, h => by
    rw [rowWord_cons, rowWord_eq_sideWord h.2]
    simp [rowPieces, sideWord, (h.1.fits_slotWord x).2]
  | [], _ :: _, _, h => h.elim
  | [], [], _ :: _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, [], h => h.elim

end FoamCat
