/-
A saddle at an end of one of the words through a layer.
-/
import Canon.Lemmas.FoamCategories.Kirby.States.LayerNormal

/-!
# Saddles in blocks

A word may have a cap and a cup more at one of its ends, above or below another.  Then so has a
row of words side by side that it is part of.

## Main definitions

* `FoamCat.SaddleAbove`, `FoamCat.SaddleBelow`: a cap and a cup more at an end of a word.

## Main results

* `FoamCat.saddle_sideWord`: side by side.
-/

open Diagram.Layered

namespace FoamCat

open PlanarPiece

/-- The word `w` is `w'` with a cap and a cup above. -/
def SaddleAbove (n : ℕ) (w w' : List PlanarPiece) : Prop :=
  ∃ j, j + 2 ≤ wordAfter n w' ∧ WordMove n w (w' ++ [.cap j, .cup j])

/-- The word `w` is `w'` with a cap and a cup below. -/
def SaddleBelow (n : ℕ) (w w' : List PlanarPiece) : Prop :=
  ∃ j, j + 2 ≤ n ∧ WordMove n w ([.cap j, .cup j] ++ w')

variable {n m : ℕ} {u v w w' : List PlanarPiece}

theorem fits_capCup {j : ℕ} (h : j + 2 ≤ n) :
    Fits n [.cap j, .cup j] ∧ wordAfter n [.cap j, .cup j] = n := by
  simp only [Fits, wordAfter, place, ins, PlanarPiece.after]
  exact ⟨⟨h, by omega, trivial⟩, by omega⟩

theorem SaddleAbove.wordAfter_eq (h : SaddleAbove n w w') : wordAfter n w = wordAfter n w' := by
  obtain ⟨j, hj, e⟩ := h
  rw [← e.wordAfter_eq, wordAfter_append, (fits_capCup hj).2]

theorem SaddleBelow.wordAfter_eq (h : SaddleBelow n w w') : wordAfter n w = wordAfter n w' := by
  obtain ⟨j, hj, e⟩ := h
  rw [← e.wordAfter_eq, wordAfter_append, (fits_capCup hj).2]

/-- A word on the left. -/
theorem SaddleAbove.beside_left (h : SaddleAbove n w w') (hu : Fits m u) (hw : Fits n w') :
    SaddleAbove (m + n) (u ++ w.map (PlanarPiece.move (wordAfter m u)))
      (u ++ w'.map (PlanarPiece.move (wordAfter m u))) := by
  obtain ⟨j, hj, e⟩ := h
  refine ⟨wordAfter m u + j, ?_, ?_⟩
  · rw [wordAfter_append, hu.wordAfter_pad, hw.wordAfter_move]
    omega
  · rw [List.append_assoc]
    refine WordMove.append_left (hu.pad n) ?_
    rw [hu.wordAfter_pad]
    simpa using e.move (wordAfter m u)

/-- A word on the right. -/
theorem SaddleAbove.beside_right (h : SaddleAbove n w w') (hw : Fits n w') (hv : Fits m v) :
    SaddleAbove (n + m) (w ++ v.map (PlanarPiece.move (wordAfter n w)))
      (w' ++ v.map (PlanarPiece.move (wordAfter n w'))) := by
  have heq := h.wordAfter_eq
  obtain ⟨j, hj, e⟩ := h
  obtain ⟨fs, fs'⟩ := fits_capCup hj
  refine ⟨j, ?_, ?_⟩
  · rw [wordAfter_append, hw.wordAfter_pad, hv.wordAfter_move]
    omega
  · rw [heq]
    refine ((e.pad m).append _).trans ?_
    rw [List.append_assoc, List.append_assoc]
    refine WordMove.append_left (hw.pad m) ?_
    rw [hw.wordAfter_pad]
    have h' := WordMove.interchange fs hv
    rwa [fs'] at h'

/-- A word on the left. -/
theorem SaddleBelow.beside_left (h : SaddleBelow n w w') (hu : Fits m u) :
    SaddleBelow (m + n) (u ++ w.map (PlanarPiece.move (wordAfter m u)))
      (u ++ w'.map (PlanarPiece.move (wordAfter m u))) := by
  obtain ⟨j, hj, e⟩ := h
  obtain ⟨fs, -⟩ := fits_capCup hj
  have h₁ : WordMove (m + n) (u ++ w.map (PlanarPiece.move (wordAfter m u)))
      (u ++ [.cap j, .cup j].map (PlanarPiece.move (wordAfter m u)) ++
        w'.map (PlanarPiece.move (wordAfter m u))) := by
    rw [List.append_assoc, ← List.map_append]
    refine WordMove.append_left (hu.pad n) ?_
    rw [hu.wordAfter_pad]
    exact e.move _
  exact ⟨m + j, by omega, h₁.trans (((WordMove.interchange hu fs).append _).trans
    (WordMove.of_eq (by simp)))⟩

/-- A word on the right. -/
theorem SaddleBelow.beside_right (h : SaddleBelow n w w') (m : ℕ) (v : List PlanarPiece) :
    SaddleBelow (n + m) (w ++ v.map (PlanarPiece.move (wordAfter n w)))
      (w' ++ v.map (PlanarPiece.move (wordAfter n w'))) := by
  have heq := h.wordAfter_eq
  obtain ⟨j, hj, e⟩ := h
  refine ⟨j, by omega, ?_⟩
  rw [heq, ← List.append_assoc]
  exact (e.pad m).append _

/-- **A saddle at an end of one word of words side by side.** -/
theorem saddle_sideWord {T₁ T₃ : List (ℕ × List PlanarPiece)} (hT₁ : IsSide T₁) (hT₃ : IsSide T₃)
    (hw : Fits n w') (h : SaddleAbove n w w' ∨ SaddleBelow n w w') :
    let L := sideWord (T₁ ++ (n, w) :: T₃)
    let L' := sideWord (T₁ ++ (n, w') :: T₃)
    let N := (sideBottoms (T₁ ++ (n, w') :: T₃)).sum
    SaddleAbove N L L' ∨ SaddleBelow N L L' := by
  obtain ⟨f₁, f₁'⟩ := fits_sideWord hT₁
  obtain ⟨f₃, -⟩ := fits_sideWord hT₃
  have hN : (sideBottoms (T₁ ++ (n, w') :: T₃)).sum =
      (sideBottoms T₁).sum + (n + (sideBottoms T₃).sum) := by
    simp
  simp only [hN]
  simp only [sideWord_append, sideWord, ← f₁']
  rcases h with h | h
  · exact Or.inl ((h.beside_right hw f₃).beside_left f₁ (fits_append.2
      ⟨hw.pad _, by rw [hw.wordAfter_pad]; exact f₃.move _⟩))
  · exact Or.inr ((h.beside_right _ _).beside_left f₁)

variable {k : Type} [CommRing k] [Nontrivial k] {N : ℕ} {X X' : List PlanarPiece}

/-- A changed entry stays one when a list is modified at a place. -/
theorem modify_split {α : Type*} (f : α → α) : ∀ (L₁ : List α) (p : ℕ) (L₃ : List α) (x x' : α),
    ∃ M₁ M₃ y y', (L₁ ++ x :: L₃).modify p f = M₁ ++ y :: M₃ ∧
      (L₁ ++ x' :: L₃).modify p f = M₁ ++ y' :: M₃ ∧
      ((p ≠ L₁.length ∧ y = x ∧ y' = x') ∨ (p = L₁.length ∧ y = f x ∧ y' = f x'))
  | [], 0, L₃, x, x' => ⟨[], L₃, f x, f x', rfl, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | [], p + 1, L₃, x, x' => ⟨[], L₃.modify p f, x, x', rfl, rfl, Or.inl ⟨by simp, rfl, rfl⟩⟩
  | z :: L₁, 0, L₃, x, x' =>
    ⟨f z :: L₁, L₃, x, x', rfl, rfl, Or.inl ⟨by simp, rfl, rfl⟩⟩
  | z :: L₁, p + 1, L₃, x, x' =>
    let ⟨M₁, M₃, y, y', h, h', hy⟩ := modify_split f L₁ p L₃ x x'
    ⟨z :: M₁, M₃, y, y', congrArg (z :: ·) h, congrArg (z :: ·) h', by simpa using hy⟩

end FoamCat
