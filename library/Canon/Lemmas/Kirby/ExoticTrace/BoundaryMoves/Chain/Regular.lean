/-
Drawings of codes, checked with boxes first.
-/
import Canon.Lemmas.Diagram.NumberedUnique.IntegerPolygons
import Canon.Lemmas.Knot.PolygonChain.BoolCheck
import Mathlib.Data.List.Pairwise

/-!
# Fast checks of drawings

Two edges whose shadows have apart boxes do not meet.  The pairs of edges are taken once each, and
only those with overlapping boxes go to the exact tests.

## Main results

* `Diagram.IntPolygons.apart_of_apartPairsB`, `Diagram.IntPolygon.apart_of_apartPairsB`: the
  condition on pairs of edges in the drawings of a code.
-/

noncomputable section

namespace Knot.PolygonChain

open Diagram.IntPolygon (SegmentsApart)

/-- An interval ends before another starts, both given by two values. -/
def beforeB (a b c d : ℤ) : Bool :=
  Bool.rec false (Bool.rec false (Bool.rec false (ltB b d) (ltB b c)) (ltB a d)) (ltB a c)

/-- The boxes of the shadows of two segments are apart. -/
def farB (p q r t : Point) : Bool :=
  Bool.rec (Bool.rec (Bool.rec (beforeB r.2.1 t.2.1 p.2.1 q.2.1) true
    (beforeB p.2.1 q.2.1 r.2.1 t.2.1)) true (beforeB r.1 t.1 p.1 q.1)) true
    (beforeB p.1 q.1 r.1 t.1)

/-- The meaning of `Knot.PolygonChain.beforeB`. -/
theorem beforeB_iff {a b c d : ℤ} : beforeB a b c d = true ↔ max a b < min c d := by
  simp only [beforeB, ltB_eq_decide]
  simp only [max_lt_iff, lt_min_iff]
  by_cases h₁ : a < c <;> by_cases h₂ : a < d <;> by_cases h₃ : b < c <;> simp [h₁, h₂, h₃]

/-- The meaning of `Knot.PolygonChain.farB`. -/
theorem farB_iff {p q r t : Point} : farB p q r t = true ↔
    max p.1 q.1 < min r.1 t.1 ∨ max r.1 t.1 < min p.1 q.1 ∨
      max p.2.1 q.2.1 < min r.2.1 t.2.1 ∨ max r.2.1 t.2.1 < min p.2.1 q.2.1 := by
  simp only [← beforeB_iff, farB]
  cases beforeB p.1 q.1 r.1 t.1 <;> cases beforeB r.1 t.1 p.1 q.1 <;>
    cases beforeB p.2.1 q.2.1 r.2.1 t.2.1 <;> simp

/-- Segments with apart boxes are apart. -/
theorem segmentsApart_of_farB {p q r t : Point} (h : farB p q r t = true) :
    SegmentsApart p q r t := by
  rcases farB_iff.1 h with h | h | h | h
  exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h)))]

/-- Apartness of segments does not depend on their order. -/
theorem segmentsApart_symm {p q r t : Point} (h : SegmentsApart p q r t) :
    SegmentsApart r t p q := by
  rcases h with h | h | h | h | h | h | h | h
  exacts [.inr (.inl h), .inl h, .inr (.inr (.inr (.inl h))), .inr (.inr (.inl h)),
    .inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))),
    .inr (.inr (.inr (.inr (.inl h)))), .inr (.inr (.inr (.inr (.inr (.inl h)))))]

/-- Every two entries of the list pass the test, the earlier one first. -/
def pairsB {α : Type*} (test : α → α → Bool) (l : List α) : Bool :=
  List.rec true (fun x xs r => Bool.rec false r
    (List.rec true (fun y _ r' => Bool.rec false r' (test x y)) xs : Bool)) l

/-- A list that passes the pairwise test. -/
theorem pairwise_of_pairsB {α : Type*} {test : α → α → Bool} :
    ∀ {l : List α}, pairsB test l = true → l.Pairwise fun x y => test x y = true
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    have hand : ∀ b r : Bool, (Bool.rec false r b : Bool) = (b && r) := fun b r => by
      cases b <;> rfl
    replace h := (hand _ _).symm.trans (show Bool.rec false (pairsB test xs) _ = true from h)
    rw [Bool.and_eq_true] at h
    refine List.pairwise_cons.2 ⟨?_, pairwise_of_pairsB h.2⟩
    obtain ⟨h, -⟩ := h
    induction xs with
    | nil => simp
    | cons y ys ih =>
      replace h := (hand _ _).symm.trans (show Bool.rec false (List.rec true _ ys) _ = true from h)
      rw [Bool.and_eq_true] at h
      exact List.forall_mem_cons.2 ⟨h.1, ih h.2⟩

end Knot.PolygonChain

namespace Diagram

open Knot.PolygonChain (farB pairsB pairwise_of_pairsB segmentsApart_of_farB segmentsApart_symm)

namespace IntPolygons

variable {k n : ℕ} {m : Fin k → ℕ} {u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ}
  {A B : Fin n → Σ j : Fin k, Fin (m j + 1)}

/-- The edges of the polygons, in a list. -/
def edgeList (m : Fin k → ℕ) : List (Σ j : Fin k, Fin (m j + 1)) :=
  (List.finRange k).flatMap fun j => (List.finRange (m j + 1)).map (Sigma.mk j)

/-- Every two edges cross, follow one another or are apart, the boxes being compared first. -/
def apartPairsB (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ)
    (A B : Fin n → Σ j : Fin k, Fin (m j + 1)) : Bool :=
  pairsB (fun p q => bif farB (tail u p) (head u p) (tail u q) (head u q) then true else
    decide ((∃ c, (A c = p ∧ B c = q) ∨ (A c = q ∧ B c = p)) ∨ Follows u p q ∨ Follows u q p ∨
      IntPolygon.SegmentsApart (tail u p) (head u p) (tail u q) (head u q))) (edgeList m)

/-- The condition of a drawing on pairs of edges, from the check. -/
theorem apart_of_apartPairsB (h : apartPairsB u A B = true) :
    ∀ p q, p = q ∨ (∃ c, (A c = p ∧ B c = q) ∨ (A c = q ∧ B c = p)) ∨
      Follows u p q ∨ Follows u q p ∨
      IntPolygon.SegmentsApart (tail u p) (head u p) (tail u q) (head u q) := by
  intro p q
  let R : (Σ j : Fin k, Fin (m j + 1)) → (Σ j : Fin k, Fin (m j + 1)) → Prop := fun p q =>
    p = q ∨ (∃ c, (A c = p ∧ B c = q) ∨ (A c = q ∧ B c = p)) ∨ Follows u p q ∨ Follows u q p ∨
      IntPolygon.SegmentsApart (tail u p) (head u p) (tail u q) (head u q)
  have : Std.Symm R := ⟨by
    rintro p q (h | ⟨c, h⟩ | h | h | h)
    exacts [.inl h.symm, .inr (.inl ⟨c, h.symm⟩), .inr (.inr (.inr (.inl h))),
      .inr (.inr (.inl h)), .inr (.inr (.inr (.inr (segmentsApart_symm h))))]⟩
  have hmem : ∀ p : Σ j : Fin k, Fin (m j + 1), p ∈ edgeList m := fun ⟨j, i⟩ =>
    List.mem_flatMap.2 ⟨j, List.mem_finRange _, List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩⟩
  refine List.Pairwise.forall_of_forall (R := R) (fun p _ => Or.inl rfl)
    ((pairwise_of_pairsB h).imp fun {p q} h => ?_) (hmem p) (hmem q)
  cases hfar : farB (tail u p) (head u p) (tail u q) (head u q)
  · simp only [hfar, cond_false, decide_eq_true_eq] at h
    exact Or.inr h
  · exact .inr (.inr (.inr (.inr (segmentsApart_of_farB hfar))))

end IntPolygons

namespace IntPolygon

variable {m n : ℕ} {u : Fin (m + 1) → ℤ × ℤ × ℤ} {A B : Fin n → Fin (m + 1)}

/-- Every two edges cross, follow one another or are apart, the boxes being compared first. -/
def apartPairsB (u : Fin (m + 1) → ℤ × ℤ × ℤ) (A B : Fin n → Fin (m + 1)) : Bool :=
  pairsB (fun i j => bif farB (u i) (u (i + 1)) (u j) (u (j + 1)) then true else
    decide ((∃ c, (A c = i ∧ B c = j) ∨ (A c = j ∧ B c = i)) ∨
      (j = i + 1 ∧ Corner u i) ∨ (i = j + 1 ∧ Corner u j) ∨
      SegmentsApart (u i) (u (i + 1)) (u j) (u (j + 1)))) (List.finRange (m + 1))

/-- The condition of a drawing on pairs of edges, from the check. -/
theorem apart_of_apartPairsB (h : apartPairsB u A B = true) :
    ∀ i j, i < j → (∃ c, (A c = i ∧ B c = j) ∨ (A c = j ∧ B c = i)) ∨
      (j = i + 1 ∧ Corner u i) ∨ (i = j + 1 ∧ Corner u j) ∨
      SegmentsApart (u i) (u (i + 1)) (u j) (u (j + 1)) := by
  intro i j hij
  let R : Fin (m + 1) → Fin (m + 1) → Prop := fun i j => i ≠ j →
    (∃ c, (A c = i ∧ B c = j) ∨ (A c = j ∧ B c = i)) ∨
      (j = i + 1 ∧ Corner u i) ∨ (i = j + 1 ∧ Corner u j) ∨
      SegmentsApart (u i) (u (i + 1)) (u j) (u (j + 1))
  have : Std.Symm R := ⟨fun p q h hne => by
    rcases h hne.symm with ⟨c, h⟩ | h | h | h
    exacts [.inl ⟨c, h.symm⟩, .inr (.inr (.inl h)), .inr (.inl h),
      .inr (.inr (.inr (segmentsApart_symm h)))]⟩
  refine List.Pairwise.forall_of_forall (R := R) (fun p _ hp => absurd rfl hp)
    ((pairwise_of_pairsB h).imp fun {p q} h _ => ?_)
    (List.mem_finRange i) (List.mem_finRange j) hij.ne
  cases hfar : farB (u p) (u (p + 1)) (u q) (u (q + 1))
  · simpa only [hfar, cond_false, decide_eq_true_eq] using h
  · exact .inr (.inr (.inr (segmentsApart_of_farB hfar)))

end IntPolygon

end Diagram

end
