/-
Cuts next to the rim of a disc.
-/
import Canon.Lemmas.FloerLinks.InnerMoves.Inside

/-!
# Cuts next to the rim

When the crossings in a disc have their corners in its interior, the segments there that reach the
rim are plain, and they are cut once next to each of their ends on the rim.

## Main definitions

* `FloerLinks.InnerMoves.stubCuts`: the cuts.

## Main results

* `FloerLinks.InnerMoves.IsInner.start_cases`, `FloerLinks.InnerMoves.IsInner.piece_cases`:
  the pieces.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink

open Classical in
/-- A segment in the disc is cut at `τ` if it starts on the rim and at `1 - τ` if it ends there. -/
def stubCuts (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (τ : ℝ) (e : Fin D.numEdges) : Finset ℝ :=
  {0, 1} ∪ (if InDisc D U e ∧ D.tail e ∉ interior U then {τ} else ∅) ∪
    (if InDisc D U e ∧ D.head e ∉ interior U then {1 - τ} else ∅)

variable {U : Set (ℝ × ℝ)} {m : ℕ} {D : DrawnDiagram} {τ : ℝ}

/-- The parameters of the cuts. -/
theorem mem_stubCuts {e : Fin D.numEdges} {x : ℝ} : x ∈ stubCuts D U τ e ↔ x = 0 ∨ x = 1 ∨
    (x = τ ∧ InDisc D U e ∧ D.tail e ∉ interior U) ∨
    (x = 1 - τ ∧ InDisc D U e ∧ D.head e ∉ interior U) := by
  unfold stubCuts
  split_ifs with h₁ h₂ h₂ <;> simp_all
  tauto

namespace IsInner

variable (h : IsInner D U m)
include h

/-- A segment in the disc reaches the rim at its ends alone. -/
theorem eq_end_of_notMem_interior {e : Fin D.numEdges} (he : InDisc D U e) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hx' : point D e x ∉ interior U) : x = 0 ∨ x = 1 := by
  by_contra hne
  rw [not_or] at hne
  exact hx' (h.point_mem_interior he
    ⟨lt_of_le_of_ne hx.1 (Ne.symm hne.1), lt_of_le_of_ne hx.2 hne.2⟩)

/-- A point of a segment outside is not in the interior. -/
theorem point_notMem_interior {e : Fin D.numEdges} (he : ¬InDisc D U e) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : point D e x ∉ interior U :=
  h.notMem_interior he (lineMap_mem_segment ℝ _ _ hx)

/-- The segments of an inner crossing end in the interior, those of the others are outside. -/
theorem crossing_cases {c : Fin D.numCrossings} {e : Fin D.numEdges}
    (he : D.overEdge c = e ∨ D.underEdge c = e) :
    (m ≤ (c : ℕ) ∧ InDisc D U e ∧ D.tail e ∈ interior U ∧ D.head e ∈ interior U) ∨
      ((c : ℕ) < m ∧ ¬InDisc D U e) := by
  have hmem : D.tail e ∈ corners D c ∧ D.head e ∈ corners D c := by
    rcases he with rfl | rfl <;> simp [corners]
  have hin : InDisc D U e ↔ m ≤ (c : ℕ) := by
    rcases he with rfl | rfl
    exacts [(h.inDisc_crossing c).1, (h.inDisc_crossing c).2]
  rcases le_or_gt m (c : ℕ) with hm | hm
  · exact .inl ⟨hm, hin.2 hm, h.corners_mem c hm hmem.1, h.corners_mem c hm hmem.2⟩
  · exact .inr ⟨hm, fun k => hm.not_ge (hin.1 k)⟩

/-- A segment in the disc that reaches the rim is plain. -/
theorem isPlain {e : Fin D.numEdges} (he : InDisc D U e)
    (hr : D.tail e ∉ interior U ∨ D.head e ∉ interior U) : D.IsPlain e := fun c => by
  constructor <;> intro hc
  all_goals
    rcases h.crossing_cases (c := c) (e := e) (by tauto) with ⟨-, -, h₁, h₂⟩ | ⟨-, h₁⟩
    · tauto
    · exact h₁ he

/-- No segment in the disc ends on the rim where one starts. -/
theorem head_ne_tail {e f : Fin D.numEdges} (he : InDisc D U e) (hf : InDisc D U f)
    (hr : D.tail e ∉ interior U) : D.head f ≠ D.tail e := by
  intro heq
  obtain ⟨e', he', hee⟩ := (h.rim e he).1.resolve_left hr
  exact he' (D.head_injective (hee.trans heq.symm) ▸ hf)

/-- A point of the rim is an end of one segment in the disc at most. -/
theorem eq_of_rim {e f : Fin D.numEdges} (he : InDisc D U e) (hf : InDisc D U f) {x y : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hp : point D e x ∉ interior U)
    (heq : point D e x = point D f y) : e = f ∧ x = y := by
  have he' : e = f → e = f ∧ x = y := by
    rintro rfl
    exact ⟨rfl, point_injective e heq⟩
  have hp' := heq ▸ hp
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp only [point_zero, point_one] at hp hp' heq
  · exact he' (D.tail_injective heq)
  · exact absurd heq.symm (h.head_ne_tail he hf hp)
  · exact absurd heq (h.head_ne_tail hf he hp')
  · exact he' (D.head_injective heq)

variable (hτ : τ ∈ Ioo (0 : ℝ) (1 / 2))
include hτ

/-- The stub cuts are cuts. -/
theorem isCuts : IsCuts D (stubCuts D U τ) where
  zero_mem e := mem_stubCuts.2 (.inl rfl)
  one_mem e := mem_stubCuts.2 (.inr (.inl rfl))
  subset e x hx := by
    rcases mem_stubCuts.1 hx with rfl | rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      constructor <;> linarith [hτ.1, hτ.2]
  over_notMem c hx := by
    rcases mem_stubCuts.1 hx with h' | h' | ⟨-, he, hr⟩ | ⟨-, he, hr⟩
    · exact (overParam_mem c).1.ne' h'
    · exact (overParam_mem c).2.ne h'
    · exact (h.isPlain he (.inl hr) c).1 rfl
    · exact (h.isPlain he (.inr hr) c).1 rfl
  under_notMem c hx := by
    rcases mem_stubCuts.1 hx with h' | h' | ⟨-, he, hr⟩ | ⟨-, he, hr⟩
    · exact (underParam_mem c).1.ne' h'
    · exact (underParam_mem c).2.ne h'
    · exact (h.isPlain he (.inl hr) c).2 rfl
    · exact (h.isPlain he (.inr hr) c).2 rfl

/-- Where a piece starts. -/
theorem start_cases (q : Fin (cutPieces D (stubCuts D U τ)).card) :
    start q = 0 ∨ (start q = τ ∧ InDisc D U (parent q) ∧ D.tail (parent q) ∉ interior U) ∨
      (start q = 1 - τ ∧ InDisc D U (parent q) ∧ D.head (parent q) ∉ interior U) := by
  obtain ⟨hm, -, h1, -⟩ := (h.isCuts hτ).piece_spec q
  rcases mem_stubCuts.1 hm with h' | h' | h' | h'
  exacts [.inl h', absurd h' h1.ne, .inr (.inl h'), .inr (.inr h')]

/-- A piece is a whole segment outside, the middle of one inside, or the part of one next to the
rim. -/
theorem piece_cases (q : Fin (cutPieces D (stubCuts D U τ)).card) :
    (¬InDisc D U (parent q) ∧ start q = 0 ∧ stop q = 1) ∨
    (InDisc D U (parent q) ∧
      (start q = 0 ∧ D.tail (parent q) ∈ interior U ∨
        start q = τ ∧ D.tail (parent q) ∉ interior U) ∧
      (stop q = 1 ∧ D.head (parent q) ∈ interior U ∨
        stop q = 1 - τ ∧ D.head (parent q) ∉ interior U)) ∨
    (InDisc D U (parent q) ∧ D.tail (parent q) ∉ interior U ∧ start q = 0 ∧ stop q = τ) ∨
    (InDisc D U (parent q) ∧ D.head (parent q) ∉ interior U ∧ start q = 1 - τ ∧
      stop q = 1) := by
  obtain ⟨hm, -, -, hm', hl, h1, hb⟩ := (h.isCuts hτ).piece_spec q
  have hτ₀ := hτ.1
  have hτ₁ := hτ.2
  rw [mem_stubCuts] at hm hm'
  by_cases he : InDisc D U (parent q)
  swap
  · simp only [he, false_and, and_false, or_false] at hm hm'
    rcases hm with e | e <;> rcases hm' with e' | e' <;>
      first | exact .inl ⟨he, e, e'⟩ | (exfalso; linarith)
  by_cases ht : D.tail (parent q) ∈ interior U <;> by_cases hh : D.head (parent q) ∈ interior U <;>
    simp only [he, ht, hh, true_and, and_true, and_false, not_true_eq_false, not_false_eq_true,
      or_false, false_or] at hm hm' ⊢
  · rcases hm with e | e <;> rcases hm' with e' | e' <;>
      first | (simp [e, e']; done) | (exfalso; linarith)
  · have hb' := hb (1 - τ) (mem_stubCuts.2 (.inr (.inr (.inr ⟨rfl, he, hh⟩))))
    rcases hm with e | e | e <;> rcases hm' with e' | e' | e' <;>
      first | (simp [e, e']; done) | (exfalso; rcases hb' with h' | h' <;> linarith)
  · have hb' := hb τ (mem_stubCuts.2 (.inr (.inr (.inl ⟨rfl, he, ht⟩))))
    rcases hm with e | e | e <;> rcases hm' with e' | e' | e' <;>
      first | (simp [e, e']; done) | (exfalso; rcases hb' with h' | h' <;> linarith)
  · have hb₁ := hb τ (mem_stubCuts.2 (.inr (.inr (.inl ⟨rfl, he, ht⟩))))
    have hb₂ := hb (1 - τ) (mem_stubCuts.2 (.inr (.inr (.inr ⟨rfl, he, hh⟩))))
    rcases hm with e | e | e | e <;> rcases hm' with e' | e' | e' | e' <;>
      first | (simp [e, e']; done) | (exfalso; rcases hb₁ with h' | h' <;> rcases hb₂ with h'' | h'' <;>
        linarith)

end IsInner

end FloerLinks.InnerMoves

end
