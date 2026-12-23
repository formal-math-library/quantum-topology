/-
The shapes of a single path of excess minus one.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.LevelTwo

/-!
# The shapes of excess minus one

A single path of excess `-1` has one of the strings `(t + 2, s + 2, 3, 2ᵗ, 4, 2ˢ)`,
`(t + 2, 2, s + 3, 2ᵗ, 4, 2ˢ)` and `(t + 3, 2, s + 3, 3, 2ᵗ, 3, 2ˢ)`, up to reversal.  They grow at
the right end only: the string of twos there lengthens and one row further left gains one.

## Main results

* `Knot.SliceRibbon.Lisca.IsShapeMinusOne.growBack`: growth keeps the shapes.
-/

open Finset

namespace Knot.SliceRibbon.Lisca

variable {v : ℕ → ℕ → ℤ} {R C : Finset ℕ} {Pl Pr N : List ℕ} {T cl co a b i s t j u : ℕ} {w : ℤ}

/-- A path `Pl, T, Pr, N` with `N` all twos, the square of `T` being `w` plus the length of `N`,
with exactly two columns of two entries: `cl` in `T` and the last row, `co` in `a` and `b`. -/
structure IsRightGrown (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) (Pl : List ℕ) (T : ℕ) (Pr N : List ℕ)
    (w : ℤ) (cl co a b : ℕ) : Prop where
  /-- The rows along the path. -/
  isStd : IsStd v R C (Pl ++ T :: (Pr ++ N))
  /-- The tail has square two. -/
  twos : ∀ x ∈ N, ip v C x x = 2
  /-- The square of the row that grows. -/
  weight : ip v C T T = w + N.length
  /-- The column of the last row. -/
  pairLast : ∀ x ∈ (T :: (Pr ++ N)).getLast?, IsPairCol v R C cl T x
  /-- The other column. -/
  pairOther : IsPairCol v R C co a b
  /-- There are no further columns with two entries. -/
  only : ∀ k x y, IsPairCol v R C k x y → k = cl ∨ k = co

/-- Growth through the column of the last row. -/
theorem IsRightGrown.growBack (hb : GrowBack v R C i s t j u)
    (hS : IsRightGrown v (R.erase s) (C.erase i) Pl T Pr N w cl co a b) (hj : j = cl)
    (hPl : Pl ≠ []) (hPr : Pr ≠ []) (hne : cl ≠ co) :
    IsRightGrown v R C Pl T Pr (N ++ [s]) w i co a b ∧
      ∀ x ∈ Pl ++ Pr, ip v C x x = ip v (C.erase i) x x := by
  subst hj
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1
    (mt List.getLast?_eq_none_iff.1 (List.cons_ne_nil T (Pr ++ N)))
  have hT : ¬ IsEnd v (R.erase s) (C.erase i) T := hS.isStd.not_isEnd hPl (by simp [hPr])
  obtain ⟨rfl, rfl⟩ : u = y ∧ t = T :=
    ((hS.pairLast y hy).symm.unique hb.pair).resolve_right fun e => hT (e.1 ▸ hb.isEnd_new)
  have hnd := List.nodup_append.1 hS.isStd.nodup
  have hmem : ∀ z ∈ Pl ++ t :: (Pr ++ N), z ∈ R.erase s := fun z hz =>
    hS.isStd.rows ▸ List.mem_toFinset.2 hz
  have hout : ∀ z ∈ Pl ++ (Pr ++ N), z ≠ t := fun z hz => by
    rcases List.mem_append.1 hz with h1 | h1
    · exact hnd.2.2 z h1 t List.mem_cons_self
    · exact ne_of_mem_of_not_mem h1 (List.nodup_cons.1 hnd.2.1).1
  have hkeep : ∀ z ∈ Pl ++ (Pr ++ N), ip v C z z = ip v (C.erase i) z z := fun z hz => by
    rw [hb.weight (hmem z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)),
      if_neg (hout z hz), add_zero]
  refine ⟨⟨?_, fun z hz => ?_, ?_, fun z hz => ?_, hb.lift hS.pairOther hne.symm,
    fun k x y hp => ?_⟩, fun z hz => hkeep z (by simp only [List.mem_append] at hz ⊢; tauto)⟩
  · simpa using hb.isStd_concat hS.isStd (by rw [getLast?_append_cons]; exact hy)
  · rcases List.mem_append.1 hz with hz | hz
    · rw [hkeep z (by simp [hz]), hS.twos z hz]
    · rw [List.mem_singleton] at hz
      exact hz ▸ hb.left_two
  · rw [hb.weight (hmem t (by simp)), hS.weight, if_pos rfl, List.length_append,
      List.length_singleton]
    push_cast
    ring
  · rw [← List.append_assoc, ← List.cons_append, List.getLast?_concat, Option.mem_some_iff] at hz
    exact hz ▸ hb.toIsPairCol.symm
  · exact (hb.pair_cases hp).imp_right fun hk => (hS.only k x y hk.2.2.2).resolve_left hk.1

/-- The string `(t + 2, s + 2, 3, 2ᵗ, 4, 2ˢ)` with its two columns. -/
def IsShapeThree (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) : Prop :=
  ∃ A B Cc E M N cl co, IsRightGrown v R C [A] B (Cc :: (M ++ [E])) N 2 cl co Cc E ∧
    ip v C A A = (M : List ℕ).length + 2 ∧ ip v C Cc Cc = 3 ∧ ip v C E E = 4 ∧
    ∀ x ∈ M, ip v C x x = 2

/-- The string `(t + 2, 2, s + 3, 2ᵗ, 4, 2ˢ)` with its two columns. -/
def IsShapeFour (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) : Prop :=
  ∃ A B Cc E M N cl co, IsRightGrown v R C [A, B] Cc (M ++ [E]) N 3 cl co B E ∧
    ip v C A A = (M : List ℕ).length + 2 ∧ ip v C B B = 2 ∧ ip v C E E = 4 ∧
    ∀ x ∈ M, ip v C x x = 2

/-- The string `(t + 3, 2, s + 3, 3, 2ᵗ, 3, 2ˢ)` with its two columns. -/
def IsShapeFive (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) : Prop :=
  ∃ A B Cc D E M N cl co, IsRightGrown v R C [A, B] Cc (D :: (M ++ [E])) N 3 cl co B D ∧
    ip v C A A = (M : List ℕ).length + 3 ∧ ip v C B B = 2 ∧ ip v C D D = 3 ∧
    ip v C E E = 3 ∧ ∀ x ∈ M, ip v C x x = 2

/-- One of the shapes of excess minus one. -/
def IsShapeMinusOne (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) : Prop :=
  IsShapeThree v R C ∨ IsShapeFour v R C ∨ IsShapeFive v R C

/-- Growth of the shapes gives one of them. -/
theorem IsShapeMinusOne.growBack (hb : GrowBack v R C i s t j u)
    (hS : IsShapeMinusOne v (R.erase s) (C.erase i)) : IsShapeMinusOne v R C := by
  have three : ∀ {A B Cc E M N cl co},
      IsRightGrown v (R.erase s) (C.erase i) [A] B (Cc :: (M ++ [E])) N 2 cl co Cc E →
      ip v (C.erase i) A A = (M : List ℕ).length + 2 → ip v (C.erase i) Cc Cc = 3 →
      ip v (C.erase i) E E = 4 → (∀ x ∈ M, ip v (C.erase i) x x = 2) → j = cl →
      IsShapeMinusOne v R C := by
    intro A B Cc E M N cl co hS hA hC hE hM hj
    have hne : cl ≠ co := fun e => by
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1
        (mt List.getLast?_eq_none_iff.1 (List.cons_ne_nil B (Cc :: (M ++ [E]) ++ N)))
      have hnd := hS.isStd.nodup
      simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
        List.mem_append, not_or] at hnd
      rcases (e ▸ hS.pairLast y hy).unique hS.pairOther with ⟨c, -⟩ | ⟨-, c⟩
      · exact hnd.2.1.1 c.symm
      · exact hnd.2.1.2.1.2.1 c.symm
    obtain ⟨hS', hw⟩ := hS.growBack hb hj (by simp) (by simp) hne
    exact .inl ⟨A, B, Cc, E, M, _, i, co, hS', by rw [hw A (by simp), hA],
      by rw [hw Cc (by simp), hC], by rw [hw E (by simp), hE],
      fun x hx => by rw [hw x (by simp [hx]), hM x hx]⟩
  have four : ∀ {A B Cc E M N cl co},
      IsRightGrown v (R.erase s) (C.erase i) [A, B] Cc (M ++ [E]) N 3 cl co B E →
      ip v (C.erase i) A A = (M : List ℕ).length + 2 → ip v (C.erase i) B B = 2 →
      ip v (C.erase i) E E = 4 → (∀ x ∈ M, ip v (C.erase i) x x = 2) → j = cl →
      IsShapeMinusOne v R C := by
    intro A B Cc E M N cl co hS hA hB hE hM hj
    have hne : cl ≠ co := fun e => by
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1
        (mt List.getLast?_eq_none_iff.1 (List.cons_ne_nil Cc (M ++ [E] ++ N)))
      have hnd := hS.isStd.nodup
      simp only [List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, List.mem_append, not_or] at hnd
      rcases (e ▸ hS.pairLast y hy).unique hS.pairOther with ⟨c, -⟩ | ⟨-, c⟩
      · exact hnd.2.1.1 c
      · exact hnd.2.2.1.1.2.1 c.symm
    obtain ⟨hS', hw⟩ := hS.growBack hb hj (by simp) (by simp) hne
    exact .inr (.inl ⟨A, B, Cc, E, M, _, i, co, hS', by rw [hw A (by simp), hA],
      by rw [hw B (by simp), hB], by rw [hw E (by simp), hE],
      fun x hx => by rw [hw x (by simp [hx]), hM x hx]⟩)
  rcases hS with ⟨A, B, Cc, E, M, N, cl, co, hS, hA, hC, hE, hM⟩ |
    ⟨A, B, Cc, E, M, N, cl, co, hS, hA, hB, hE, hM⟩ |
    ⟨A, B, Cc, D, E, M, N, cl, co, hS, hA, hB, hD, hE, hM⟩
  · rcases hS.only j u t hb.pair with hj | hj
    · exact three hS hA hC hE hM hj
    · subst hj
      rcases hS.pairOther.unique hb.pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hb.isEnd_new
          ((show IsStd v (R.erase s) (C.erase i) ([A, B] ++ u :: (M ++ [t] ++ N)) by
            simpa using hS.isStd).not_isEnd (by simp) (by simp))
      · obtain rfl : N = [] := by
          by_contra hne
          exact (show IsStd v (R.erase s) (C.erase i) (([A, B, t] ++ M) ++ u :: N) by
            simpa using hS.isStd).not_isEnd (by simp) hne hb.isEnd_new
        refine four (A := A) (B := B) (Cc := t) (E := u) (M := M) (N := []) (cl := j) (co := cl)
          ⟨by simpa using hS.isStd, by simp, by simpa using hC, ?_, ?_, ?_⟩ hA ?_ hE hM rfl
        · intro x hx
          rw [List.append_nil, ← List.cons_append, List.getLast?_concat, Option.mem_some_iff] at hx
          exact hx ▸ hS.pairOther
        · exact hS.pairLast u (by simp [List.getLast?_cons])
        · exact fun k x y hp => (hS.only k x y hp).symm
        · simpa using hS.weight
  · rcases hS.only j u t hb.pair with hj | hj
    · exact four hS hA hB hE hM hj
    · subst hj
      rcases hS.pairOther.unique hb.pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hb.isEnd_new
          ((show IsStd v (R.erase s) (C.erase i) ([A] ++ u :: Cc :: (M ++ [t] ++ N)) by
            simpa using hS.isStd).not_isEnd (by simp) (by simp))
      · obtain rfl : N = [] := by
          by_contra hne
          exact (show IsStd v (R.erase s) (C.erase i) (([A, t, Cc] ++ M) ++ u :: N) by
            simpa using hS.isStd).not_isEnd (by simp) hne hb.isEnd_new
        refine three (A := A) (B := t) (Cc := Cc) (E := u) (M := M) (N := []) (cl := j) (co := cl)
          ⟨by simpa using hS.isStd, by simp, by simpa using hB, ?_, ?_, ?_⟩ hA ?_ hE hM rfl
        · intro x hx
          rw [List.append_nil, ← List.cons_append, ← List.cons_append, List.getLast?_concat,
            Option.mem_some_iff] at hx
          exact hx ▸ hS.pairOther
        · exact hS.pairLast u (by simp [List.getLast?_cons])
        · exact fun k x y hp => (hS.only k x y hp).symm
        · simpa using hS.weight
  · have hne : cl ≠ co := fun e => by
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1
        (mt List.getLast?_eq_none_iff.1 (List.cons_ne_nil Cc (D :: (M ++ [E]) ++ N)))
      have hnd := hS.isStd.nodup
      simp only [List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, List.mem_append, not_or] at hnd
      rcases (e ▸ hS.pairLast y hy).unique hS.pairOther with ⟨c, -⟩ | ⟨-, c⟩
      · exact hnd.2.1.1 c
      · exact hnd.2.2.1.1 c.symm
    rcases hS.only j u t hb.pair with hj | hj
    · obtain ⟨hS', hw⟩ := hS.growBack hb hj (by simp) (by simp) hne
      exact .inr (.inr ⟨A, B, Cc, D, E, M, _, i, co, hS', by rw [hw A (by simp), hA],
        by rw [hw B (by simp), hB], by rw [hw D (by simp), hD], by rw [hw E (by simp), hE],
        fun x hx => by rw [hw x (by simp [hx]), hM x hx]⟩)
    · subst hj
      rcases hS.pairOther.unique hb.pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hb.isEnd_new
          ((show IsStd v (R.erase s) (C.erase i) ([A] ++ u :: (Cc :: t :: (M ++ [E]) ++ N)) by
            simpa using hS.isStd).not_isEnd (by simp) (by simp))
      · exact absurd hb.isEnd_new
          ((show IsStd v (R.erase s) (C.erase i) ([A, t, Cc] ++ u :: (M ++ [E] ++ N)) by
            simpa using hS.isStd).not_isEnd (by simp) (by simp))

end Knot.SliceRibbon.Lisca
