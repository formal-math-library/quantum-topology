/-
The slices of tangle diagrams that are given by rows of elementary pieces.
-/
import Canon.Lemmas.BMW.TangleEval.Invariance
import Canon.Lemmas.BMW.TangleMoves
import Canon.Lemmas.Diagram.SlicedStateSum
import Canon.Lemmas.Links2.Proofs.SlicedTangle.UnorientedLifts
import Canon.Published2.SlicedTangle

/-!
# Rows cut into slices

The official tangle diagrams without directions are words of rows of elementary pieces. The proofs
use words of slices, each with one crossing, minimum or maximum. So a row is cut into the slices of
its pieces, from the left to the right. Directions of the strands can be taken through the official
isotopies of such diagrams.

## Main definition

* `wordSlices`: the slices of a diagram.

## Main result

* `liftsFrom_of_isIsotopic`: isotopic diagrams carry directions of the strands to each other.
-/

namespace Published2.Links.UnorientedLifts

open Canon (TangleEnd UnorientedSlice UnorientedGenerator)
open Canon.UnorientedWord
open Diagram Diagram.Sliced

/-- The slices of an elementary piece: one, or none for a vertical strand. -/
def pieceSlices : Elementary → List UnorientedSlice
  | .id => []
  | .crossPos => [⟨0, .crossing true, 0⟩]
  | .crossNeg => [⟨0, .crossing false, 0⟩]
  | .max => [⟨0, .cap, 0⟩]
  | .min => [⟨0, .cup, 0⟩]

/-- The slices of a row, its pieces being met from the left to the right. -/
def rowSlices : List Elementary → List UnorientedSlice
  | [] => []
  | e :: s => (pieceSlices e).map (·.whisker 0 (simpleEnds s false)) ++
      (rowSlices s).map (·.whisker (e.ends true) 0)

/-- The slices of a diagram, from the bottom row up. -/
def wordSlices (W : List (List Elementary)) : List UnorientedSlice := W.reverse.flatMap rowSlices

theorem whisker_whisker (x : UnorientedSlice) (l r l' r' : ℕ) :
    (x.whisker l r).whisker l' r' = x.whisker (l' + l) (r + r') := by
  simp [UnorientedSlice.whisker, Nat.add_assoc]

/-- The slices of two rows side by side. -/
theorem rowSlices_append (s s' : List Elementary) :
    rowSlices (s ++ s') = (rowSlices s).map (·.whisker 0 (simpleEnds s' false)) ++
      (rowSlices s').map (·.whisker (simpleEnds s true) 0) := by
  induction s with
  | nil => simp [rowSlices, simpleEnds, UnorientedSlice.whisker]
  | cons e s ih =>
    simp only [List.cons_append, rowSlices, ih, List.map_append, List.map_map, Function.comp_def,
      whisker_whisker, simpleEnds_append_row, Nat.add_zero, Nat.zero_add, List.append_assoc]
    rfl

theorem rowSlices_replicate (k : ℕ) : rowSlices (.replicate k .id) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, rowSlices, ih, pieceSlices]

/-- Vertical strands beside a row. -/
theorem rowSlices_pad (l r : ℕ) (s : List Elementary) :
    rowSlices (pad l r s) = (rowSlices s).map (·.whisker l r) := by
  simp [pad, rowSlices_append, rowSlices_replicate, simpleEnds_replicate_id, Function.comp_def,
    whisker_whisker]

theorem wordSlices_append (u v : List (List Elementary)) :
    wordSlices (u ++ v) = wordSlices v ++ wordSlices u := by
  simp [wordSlices]

theorem wordSlices_singleton (s : List Elementary) : wordSlices [s] = rowSlices s := by
  simp [wordSlices]

theorem wordSlices_pad (l r : ℕ) (W : List (List Elementary)) :
    wordSlices (W.map (pad l r)) = (wordSlices W).map (·.whisker l r) := by
  simp [wordSlices, ← List.map_reverse, List.flatMap_map, List.map_flatMap, rowSlices_pad]

/-- The slices of a row lead from its ends below to those above. -/
theorem isPath_rowSlices (s : List Elementary) :
    Canon.UnorientedSlicedTangle.IsPath (simpleEnds s false) (rowSlices s) (simpleEnds s true) := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    have h₁ : Canon.UnorientedSlicedTangle.IsPath (e.ends false) (pieceSlices e) (e.ends true) := by
      cases e
      exacts [rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
    have h₂ := isPath_whisker 0 (simpleEnds s false) h₁
    have h₃ := isPath_whisker (e.ends true) 0 ih
    simp only [simpleEnds, List.map_cons, List.sum_cons, Nat.zero_add, Nat.add_zero] at h₂ h₃ ⊢
    exact h₂.append h₃

theorem isPath_wordSlices {W : List (List Elementary)} {b t : ℕ} (h : IsSliced W b t) :
    Canon.UnorientedSlicedTangle.IsPath b (wordSlices W) t := by
  induction W generalizing t with
  | nil => exact h
  | cons s W ih =>
    rw [← List.singleton_append, wordSlices_append, wordSlices_singleton]
    exact (ih h.2).append (h.1 ▸ isPath_rowSlices s)

/-- The slices of both sides of a local move carry directions of the strands to each other. -/
theorem exists_lifts_of_local {L R : List (List Elementary)}
    (h : IsLocalRegularMove L R ∨ ∃ X ∈ [Elementary.crossPos, Elementary.crossNeg],
      L = [[.id, .max], [X, .id], [.id, .min]] ∧ R = [[.id]]) :
    L ≠ [] ∧ ∃ b t, IsSliced L b t ∧ IsSliced R b t ∧
      LiftsFrom b (wordSlices L) (wordSlices R) ∧ LiftsFrom b (wordSlices R) (wordSlices L) := by
  rcases h with (h | ⟨s, s', rfl, rfl | rfl⟩) | ⟨X, hX, rfl, rfl⟩
  · simp only [regularMoves, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by simp, 0, 0, by decide, by decide, .refl _ _, .refl _ _⟩
    · exact ⟨by simp, 2, 2, by decide, by decide, liftsFrom_second false⟩
    · exact ⟨by simp, 2, 2, by decide, by decide, liftsFrom_second true⟩
    · exact ⟨by simp, 3, 3, by decide, by decide, liftsFrom_third⟩
    · exact ⟨by simp, 1, 1, by decide, by decide, liftsFrom_zigzagLeft⟩
    · exact ⟨by simp, 1, 1, by decide, by decide, liftsFrom_zigzagRight⟩
    · exact ⟨by simp, 3, 1, by decide, by decide, liftsFrom_turn true⟩
    · exact ⟨by simp, 3, 1, by decide, by decide, liftsFrom_turn false⟩
  · refine ⟨by simp, _, _, ⟨rfl, rfl⟩, ?_, ?_⟩
    · simp [IsSliced, simpleEnds_append_row, simpleEnds_replicate_id]
    have h := liftsFrom_exchange (isPath_rowSlices s) (isPath_rowSlices s')
    rw [← simpleEnds_append_row] at h
    convert h using 2 <;>
      simp [wordSlices, rowSlices_append, rowSlices_replicate, simpleEnds_replicate_id]
  · have e : wordSlices [.replicate (simpleEnds s true) .id ++ s',
        s ++ .replicate (simpleEnds s' false) .id] = wordSlices [s ++ s'] := by
      simp [wordSlices, rowSlices_append, rowSlices_replicate, simpleEnds_replicate_id]
    exact ⟨by simp, _, _, ⟨rfl, rfl⟩,
      by simp [IsSliced, simpleEnds_append_row, simpleEnds_replicate_id],
      e ▸ .refl _ _, e ▸ .refl _ _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · exact ⟨by simp, 1, 1, by decide, by decide, liftsFrom_curl true⟩
    · exact ⟨by simp, 1, 1, by decide, by decide, liftsFrom_curl false⟩

/-- **Isotopic diagrams carry directions of the strands to each other.** -/
theorem liftsFrom_of_isIsotopic {b t : ℕ}
    {D D' : {w : List (List Elementary) // IsSliced w b t}} (h : SlicedTangle.IsIsotopic D D') :
    LiftsFrom b (wordSlices D.1) (wordSlices D'.1) ∧
      LiftsFrom b (wordSlices D'.1) (wordSlices D.1) := by
  induction h with
  | refl D => exact ⟨.refl _ _, .refl _ _⟩
  | symm D D' _ ih => exact ih.symm
  | trans D D' D'' _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih'.2.trans ih.2⟩
  | rel D D' h =>
    obtain ⟨u, v, L, R, l, r, h, hD, hD'⟩ : ∃ (u v L R : List (List Elementary)) (l r : ℕ),
        (IsLocalRegularMove L R ∨ ∃ X ∈ [Elementary.crossPos, Elementary.crossNeg],
          L = [[.id, .max], [X, .id], [.id, .min]] ∧ R = [[.id]]) ∧
        D.1 = u ++ L.map (pad l r) ++ v ∧ D'.1 = u ++ R.map (pad l r) ++ v := by
      rcases h with ⟨u, v, L, R, l, r, h, e⟩ | ⟨u, v, l, r, X, hX, e⟩
      exacts [⟨u, v, L, R, l, r, .inl h, e⟩, ⟨u, v, _, _, l, r, .inr ⟨X, hX, rfl, rfl⟩, e⟩]
    obtain ⟨hL, b', t', hs, hs', h₁, h₂⟩ := exists_lifts_of_local h
    have hw := D.2
    rw [hD, List.append_assoc] at hw
    obtain ⟨m, -, hw⟩ := Weights.isSliced_split hw
    obtain ⟨m', hLp, hv⟩ := Weights.isSliced_split hw
    obtain ⟨rfl, -⟩ := TangleEval.isSliced_unique (by simpa using hL) hLp
      (isSliced_padded hs l r)
    rw [Nat.add_assoc] at hv
    rw [hD, hD', List.append_assoc, List.append_assoc]
    simp only [wordSlices_append, wordSlices_pad, List.append_assoc]
    exact ⟨h₁.context (isPath_wordSlices hs) (isPath_wordSlices hv),
      h₂.context (isPath_wordSlices hs') (isPath_wordSlices hv)⟩

end Published2.Links.UnorientedLifts
