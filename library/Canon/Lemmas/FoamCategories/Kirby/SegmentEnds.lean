/-
The ends of the segments of a layer are its slots.
-/
import Canon.Lemmas.FoamCategories.Kirby.BlockChange
import Canon.Lemmas.FoamCategories.Kirby.CableSurgery

/-!
# The ends of segments

A point of the lower level of a layer is an end of the segment that the slots below assign to it,
and a point of the upper level of the one that the slots above assign to it.  Two segments that
share an end are in consecutive layers, and the way round a component passes from each segment
to another one at a shared end.

## Main results

* `FoamCat.isEnd_layerSegments`: the ends of a segment from the slots.
* `FoamCat.exists_slots_of_sharedEnd`: a shared end of two segments.
* `FoamCat.TangleMarking.follows_path`: consecutive segments of the way round a component.
-/

open Diagram.Layered

namespace FoamCat

variable {r : ℕ}

theorem isEnd_ofUpward (x : TangleStrand r) (A B P : ℕ × ℕ) :
    ((Segment.ofUpward x A B).tail = P ∨ (Segment.ofUpward x A B).head = P) ↔ A = P ∨ B = P := by
  unfold Segment.ofUpward
  split
  exacts [Iff.rfl, or_comm]

theorem tail_ne_head_ofUpward (x : TangleStrand r) {A B : ℕ × ℕ} (h : A ≠ B) :
    (Segment.ofUpward x A B).tail ≠ (Segment.ofUpward x A B).head := by
  unfold Segment.ofUpward
  split
  exacts [h, h.symm]

/-- The slots below a crossing. -/
theorem getElem?_crossBottom (p q i t : ℕ) :
    (List.range p ++ [p, p + 1] ++ List.range' (p + 2) q)[i]? = some t ↔
      i < p + 2 + q ∧ t = i := by
  rw [getElem?_slots]
  by_cases h : i < p
  · simp [h, show ¬ p ≤ i by omega]; omega
  by_cases h' : i < p + 2
  · rcases (show i = p ∨ i = p + 1 by omega) with rfl | rfl <;> simp [eq_comm] <;> omega
  · simp [h, show i - p ≥ 2 by omega, List.getElem?_eq_none]; omega

/-- The slots above a crossing. -/
theorem getElem?_crossTop (p q i t : ℕ) :
    (List.range p ++ [p + 1, p] ++ List.range' (p + 2) q)[i]? = some t ↔
      i < p + 2 + q ∧ t = if i = p then p + 1 else if i = p + 1 then p else i := by
  rw [getElem?_slots]
  by_cases h : i < p
  · simp [h, show ¬ p ≤ i by omega, show i ≠ p by omega, show i ≠ p + 1 by omega]; omega
  by_cases h' : i < p + 2
  · rcases (show i = p ∨ i = p + 1 by omega) with rfl | rfl <;> simp [eq_comm] <;> omega
  · simp [h, show i - p ≥ 2 by omega, show i ≠ p by omega, show i ≠ p + 1 by omega,
      List.getElem?_eq_none]
    omega

/-- An entry of a list in three parts. -/
theorem getElem?_three {α : Type} {A B C : List α} {s : ℕ} {x : α}
    (h : (A ++ B ++ C)[s]? = some x) :
    (s < A.length ∧ A[s]? = some x) ∨
      (A.length ≤ s ∧ s < A.length + B.length ∧ B[s - A.length]? = some x) ∨
        (A.length + B.length ≤ s ∧ s < A.length + B.length + C.length ∧
          C[s - (A.length + B.length)]? = some x) := by
  obtain ⟨hs, -⟩ := List.getElem?_eq_some_iff.1 h
  simp only [List.length_append] at hs
  rw [List.getElem?_append, List.getElem?_append, List.length_append] at h
  split_ifs at h with h₁ h₂
  · exact Or.inl ⟨h₂, h⟩
  · exact Or.inr (Or.inl ⟨by omega, h₁, h⟩)
  · exact Or.inr (Or.inr ⟨by omega, hs, h⟩)

/-- **The ends of a segment** are the points that the slots assign to it, and they are two
points. -/
theorem isEnd_layerSegments {l : TangleLayer r} {j s : ℕ} {σ : Segment r}
    (h : (layerSegments l j)[s]? = some σ) :
    (∀ P : ℕ × ℕ, (σ.tail = P ∨ σ.head = P) ↔
      (P.1 = j ∧ (bottomSlots l)[P.2]? = some s) ∨
        (P.1 = j + 1 ∧ (topSlots l)[P.2]? = some s)) ∧ σ.tail ≠ σ.head := by
  obtain ⟨pw, piece, qw⟩ := l
  rcases piece with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals simp only [layerSegments, Piece.dom, Piece.cod] at h
  all_goals
    rcases getElem?_three h with ⟨h₁, h₂⟩ | ⟨h₁, h₁', h₂⟩ | ⟨h₁, h₁', h₂⟩
  all_goals simp only [List.length_mapIdx, List.length_cons, List.length_nil] at h₁
  all_goals first
    | simp only [List.length_mapIdx, List.length_cons, List.length_nil] at h₁'
    | skip
  all_goals simp only [List.getElem?_mapIdx, List.length_mapIdx, Option.map_eq_some_iff] at h₂
  all_goals first
    | (obtain ⟨z, -, rfl⟩ := h₂)
    | (rcases (show s = pw.length ∨ s = pw.length + 1 by omega) with rfl | rfl <;>
        simp at h₂ <;> try subst h₂)
  all_goals refine ⟨fun P => ?_, tail_ne_head_ofUpward _ (by simp [Prod.ext_iff])⟩
  all_goals
    rw [isEnd_ofUpward]
    simp only [Prod.ext_iff, bottomSlots, topSlots, getElem?_straightSlots,
      getElem?_doubleSlots, getElem?_crossBottom, getElem?_crossTop, List.length_cons,
      List.length_nil]
    split_ifs <;> omega

variable {ls : List (TangleLayer r)}

/-- The layer of a segment. -/
theorem segmentAt_eq_some {s : ℕ × ℕ} {σ : Segment r} :
    segmentAt ls s = some σ ↔
      ∃ l, ls[s.1]? = some l ∧ (layerSegments l s.1)[s.2]? = some σ := by
  simp [segmentAt, Option.bind_eq_some_iff]

/-- **Two segments with a shared end** are in consecutive layers. -/
theorem exists_slots_of_sharedEnd {s s' : ℕ × ℕ} {σ τ : Segment r} (hne : s ≠ s')
    (hs : segmentAt ls s = some σ) (hs' : segmentAt ls s' = some τ) {P : ℕ × ℕ}
    (hP : σ.tail = P ∨ σ.head = P) (hP' : τ.tail = P ∨ τ.head = P) :
    ∃ l l', ls[s.1]? = some l ∧ ls[s'.1]? = some l' ∧
      ((P.1 = s.1 ∧ s.1 = s'.1 + 1 ∧ (bottomSlots l)[P.2]? = some s.2 ∧
          (topSlots l')[P.2]? = some s'.2) ∨
        (P.1 = s.1 + 1 ∧ s'.1 = s.1 + 1 ∧ (topSlots l)[P.2]? = some s.2 ∧
          (bottomSlots l')[P.2]? = some s'.2)) := by
  obtain ⟨l, hl, hσ⟩ := segmentAt_eq_some.1 hs
  obtain ⟨l', hl', hτ⟩ := segmentAt_eq_some.1 hs'
  refine ⟨l, l', hl, hl', ?_⟩
  rcases ((isEnd_layerSegments hσ).1 P).1 hP with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;>
    rcases ((isEnd_layerSegments hτ).1 P).1 hP' with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩
  · obtain rfl : l = l' := Option.some_injective _ (by rw [← hl, ← hl', ← a₁, b₁])
    exact absurd (Prod.ext (a₁.symm.trans b₁) (Option.some_injective _ (a₂.symm.trans b₂))) hne
  · exact Or.inl ⟨a₁, by omega, a₂, b₂⟩
  · exact Or.inr ⟨a₁, by omega, a₂, b₂⟩
  · have e : s.1 = s'.1 := by omega
    obtain rfl : l = l' := Option.some_injective _ (by rw [← hl, ← hl', e])
    exact absurd (Prod.ext e (Option.some_injective _ (a₂.symm.trans b₂))) hne

namespace TangleMarking

variable {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) (i : Fin r)

/-- The way round a component passes from each segment to the next and from the last to the
first. -/
theorem follows_path {p q : ℕ} (hp : p < (M.path i).length) (hq : q < (M.path i).length)
    (h : q = p + 1 ∨ p + 1 = (M.path i).length ∧ q = 0) :
    Follows T.layers (M.path i)[p] (M.path i)[q] := by
  obtain ⟨⟨-, -, -, hchain⟩, -⟩ := M.isCircuit i
  have hlen : p + 1 < (M.path i ++ (M.path i).take 1).length := by simp; omega
  have h' := (List.isChain_iff_getElem.1 hchain) p hlen
  rw [List.getElem_append_left hp] at h'
  rcases h with rfl | ⟨h, rfl⟩
  · rwa [List.getElem_append_left hq] at h'
  · rw [List.getElem_append_right (by omega)] at h'
    simpa [h] using h'

/-- A component has two segments at least. -/
theorem one_lt_length_path : 1 < (M.path i).length := by
  obtain ⟨⟨hne, -, -, -⟩, -⟩ := M.isCircuit i
  have hpos := List.length_pos_iff.2 hne
  by_contra hle
  obtain ⟨σ, τ, hσ, hτ, e⟩ := M.follows_path i hpos hpos (Or.inr ⟨by omega, rfl⟩)
  obtain rfl : σ = τ := Option.some_injective _ (hσ.symm.trans hτ)
  obtain ⟨l, -, hl⟩ := segmentAt_eq_some.1 hσ
  exact (isEnd_layerSegments hl).2 e.symm

end TangleMarking

end FoamCat
