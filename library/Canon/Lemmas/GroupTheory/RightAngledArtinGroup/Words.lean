/-
Words in right-angled Artin groups.
-/
import Canon.GroupTheory.RightAngledArtinGroup
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Common

/-!
# Words in right-angled Artin groups

A word is a list of letters `V × Bool`, the letter `(a, true)` standing for the generator at `a`
and `(a, false)` for its inverse, as for free groups. Two words differ by a *shuffle* when
adjacent commuting letters have been interchanged; a word is *reduced* when no letter can be
shuffled next to its inverse.

* `wordProd_eq_iff_shuffle`: two reduced words have the same value exactly when they differ by a
  shuffle. The proof lets the group act on the classes of reduced words.
* `exists_reduceStep`: every word turns into a reduced one by interchanges and cancellations.
* `reduced_iff_forall_length_le`: reduced words are the shortest words of their values.
-/

namespace SimpleGraph.RightAngledArtinGroup

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- The inverse of a letter. -/
def letterInv (x : V × Bool) : V × Bool := (x.1, !x.2)

/-- The inverse of the inverse of a letter is the letter. -/
@[simp] theorem letterInv_letterInv (x : V × Bool) : letterInv (letterInv x) = x := by
  simp [letterInv]

/-- The inverse of a letter has the same vertex. -/
@[simp] theorem letterInv_fst (x : V × Bool) : (letterInv x).1 = x.1 := rfl

/-- A letter differs from its inverse. -/
theorem letterInv_ne (x : V × Bool) : letterInv x ≠ x := by
  rcases x with ⟨v, _ | _⟩ <;> simp [letterInv]

/-- Letters at adjacent vertices are different. -/
theorem ne_of_adj {x y : V × Bool} (h : G.Adj x.1 y.1) : x ≠ y := by
  rintro rfl
  exact G.irrefl h

variable (G) in
/-- The value of a letter in the right-angled Artin group. -/
def letterVal (x : V × Bool) : G.RightAngledArtinGroup :=
  if x.2 then G.artinGenerator x.1 else (G.artinGenerator x.1)⁻¹

variable (G) in
/-- The value of a word in the right-angled Artin group. -/
def wordProd (w : List (V × Bool)) : G.RightAngledArtinGroup := (w.map (letterVal G)).prod

/-- The value of the empty word. -/
@[simp] theorem wordProd_nil : wordProd G ([] : List (V × Bool)) = 1 := rfl

/-- The value of a word with a first letter. -/
@[simp] theorem wordProd_cons (x : V × Bool) (w : List (V × Bool)) :
    wordProd G (x :: w) = letterVal G x * wordProd G w := by
  simp [wordProd]

/-- The value of a concatenation. -/
@[simp] theorem wordProd_append (w w' : List (V × Bool)) :
    wordProd G (w ++ w') = wordProd G w * wordProd G w' := by
  simp [wordProd]

/-- The value of the inverse letter. -/
@[simp] theorem letterVal_letterInv (x : V × Bool) :
    letterVal G (letterInv x) = (letterVal G x)⁻¹ := by
  rcases x with ⟨v, _ | _⟩ <;> simp [letterVal, letterInv]

/-- The value of the inverse word. -/
@[simp] theorem wordProd_invRev (w : List (V × Bool)) :
    wordProd G (FreeGroup.invRev w) = (wordProd G w)⁻¹ := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [FreeGroup.invRev_cons, wordProd_append, ih, wordProd_cons, mul_inv_rev]
    simp [FreeGroup.invRev, ← letterVal_letterInv, letterInv]

variable (G) in
/-- The generators at the two ends of an edge commute. -/
theorem commute_artinGenerator {a b : V} (h : G.Adj a b) :
    Commute (G.artinGenerator a) (G.artinGenerator b) := by
  have e := PresentedGroup.one_of_mem (rels := G.edgeCommutators)
    (show FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹ ∈
      G.edgeCommutators from ⟨a, b, h, rfl⟩)
  simp only [map_mul, map_inv] at e
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp e)

/-- Letters at adjacent vertices have commuting values. -/
theorem commute_letterVal {x y : V × Bool} (h : G.Adj x.1 y.1) :
    Commute (letterVal G x) (letterVal G y) := by
  have := commute_artinGenerator G h
  rcases x with ⟨a, _ | _⟩ <;> rcases y with ⟨b, _ | _⟩
  · exact Commute.inv_inv this
  · exact Commute.inv_left this
  · exact Commute.inv_right this
  · exact this

/-! ### Shuffles -/

variable (G) in
/-- Two words differ by interchanges of adjacent commuting letters. -/
inductive Shuffle : List (V × Bool) → List (V × Bool) → Prop
  | refl (w) : Shuffle w w
  | cons (x) {w w'} : Shuffle w w' → Shuffle (x :: w) (x :: w')
  | swap (x y w) : G.Adj x.1 y.1 → Shuffle (x :: y :: w) (y :: x :: w)
  | trans {w₁ w₂ w₃} : Shuffle w₁ w₂ → Shuffle w₂ w₃ → Shuffle w₁ w₃

attribute [refl] Shuffle.refl

/-- Shuffles can be undone. -/
theorem Shuffle.symm {w w' : List (V × Bool)} (h : Shuffle G w w') : Shuffle G w' w := by
  induction h with
  | refl w => exact .refl w
  | cons x _ ih => exact .cons x ih
  | swap x y w h => exact .swap y x w h.symm
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

/-- Shuffles keep the length. -/
theorem Shuffle.length_eq {w w' : List (V × Bool)} (h : Shuffle G w w') :
    w.length = w'.length := by
  induction h <;> simp_all

/-- A shuffle is a permutation. -/
theorem Shuffle.perm {w w' : List (V × Bool)} (h : Shuffle G w w') : w.Perm w' := by
  induction h with
  | refl w => exact .refl w
  | cons x _ ih => exact ih.cons x
  | swap x y w _ => exact .swap y x w
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Shuffles keep the value. -/
theorem Shuffle.wordProd_eq {w w' : List (V × Bool)} (h : Shuffle G w w') :
    wordProd G w = wordProd G w' := by
  induction h with
  | refl w => rfl
  | cons x _ ih => simp [ih]
  | swap x y w h =>
    simp only [wordProd_cons, ← mul_assoc, (commute_letterVal h).eq]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A shuffle of the front part of a word. -/
theorem Shuffle.append_right {w w' : List (V × Bool)} (h : Shuffle G w w')
    (t : List (V × Bool)) : Shuffle G (w ++ t) (w' ++ t) := by
  induction h with
  | refl w => rfl
  | cons x _ ih => exact .cons x ih
  | swap x y w h => exact .swap x y _ h
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A shuffle of the back part of a word. -/
theorem Shuffle.append_left {w w' : List (V × Bool)} (h : Shuffle G w w')
    (t : List (V × Bool)) : Shuffle G (t ++ w) (t ++ w') := by
  induction t with
  | nil => exact h
  | cons x t ih => exact .cons x ih

/-! ### Letters that can be moved to the front -/

open scoped Classical in
variable (G) in
/-- `takeLetter G x w` is the word `w` without its first letter at the vertex of `x`, if that
letter is `x` and commutes with all letters before it; otherwise it is `none`. -/
noncomputable def takeLetter (x : V × Bool) : List (V × Bool) → Option (List (V × Bool))
  | [] => none
  | y :: w => if y = x then some w else
      if G.Adj y.1 x.1 then (takeLetter x w).map (y :: ·) else none

/-- No letter can be taken from the empty word. -/
@[simp] theorem takeLetter_nil (x : V × Bool) : takeLetter G x [] = none := rfl

/-- The first letter can be taken. -/
@[simp] theorem takeLetter_cons_self (x : V × Bool) (w : List (V × Bool)) :
    takeLetter G x (x :: w) = some w := by
  simp [takeLetter]

/-- A letter is taken past a commuting first letter. -/
theorem takeLetter_cons_of_adj {x y : V × Bool} (h : G.Adj y.1 x.1) (w : List (V × Bool)) :
    takeLetter G x (y :: w) = (takeLetter G x w).map (y :: ·) := by
  simp [takeLetter, ne_of_adj h, h]

/-- A letter that can be taken past a different first letter commutes with it. -/
theorem adj_of_takeLetter_cons {x y : V × Bool} {w w' : List (V × Bool)} (hne : y ≠ x)
    (h : takeLetter G x (y :: w) = some w') :
    G.Adj y.1 x.1 ∧ ∃ v, takeLetter G x w = some v ∧ w' = y :: v := by
  by_cases ha : G.Adj y.1 x.1
  · rw [takeLetter_cons_of_adj ha, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    exact ⟨ha, v, hv, rfl⟩
  · simp [takeLetter, hne, ha] at h

/-- A word is a shuffle of a letter taken from it followed by the rest. -/
theorem shuffle_of_takeLetter {x : V × Bool} {w w' : List (V × Bool)}
    (h : takeLetter G x w = some w') : Shuffle G w (x :: w') := by
  induction w generalizing w' with
  | nil => simp at h
  | cons y w ih =>
    by_cases hyx : y = x
    · subst hyx
      obtain rfl : w = w' := by simpa using h
      rfl
    · obtain ⟨ha, v, hv, rfl⟩ := adj_of_takeLetter_cons hyx h
      exact (Shuffle.cons y (ih hv)).trans (.swap y x v ha)

/-- Where a letter taken from a word stood. -/
theorem exists_of_takeLetter {x : V × Bool} {w w' : List (V × Bool)}
    (h : takeLetter G x w = some w') :
    ∃ u v, w = u ++ x :: v ∧ w' = u ++ v ∧ ∀ y ∈ u, G.Adj y.1 x.1 := by
  induction w generalizing w' with
  | nil => simp at h
  | cons y w ih =>
    by_cases hyx : y = x
    · subst hyx
      obtain rfl : w = w' := by simpa using h
      exact ⟨[], w, rfl, rfl, by simp⟩
    · obtain ⟨ha, v, hv, rfl⟩ := adj_of_takeLetter_cons hyx h
      obtain ⟨u, t, rfl, rfl, hu⟩ := ih hv
      exact ⟨y :: u, t, rfl, rfl, by simpa [ha] using hu⟩

/-- A letter can be taken through a prefix of commuting letters. -/
theorem takeLetter_append_of_adj {x : V × Bool} {u : List (V × Bool)}
    (hu : ∀ y ∈ u, G.Adj y.1 x.1) (v : List (V × Bool)) :
    takeLetter G x (u ++ v) = (takeLetter G x v).map (u ++ ·) := by
  induction u with
  | nil => simp
  | cons y u ih =>
    rw [List.forall_mem_cons] at hu
    rw [List.cons_append, takeLetter_cons_of_adj hu.1, ih hu.2, Option.map_map]
    rfl

/-- A letter taken from the front part can be taken from the word. -/
theorem takeLetter_append {x : V × Bool} {u u' : List (V × Bool)}
    (h : takeLetter G x u = some u') (v : List (V × Bool)) :
    takeLetter G x (u ++ v) = some (u' ++ v) := by
  obtain ⟨p, q, rfl, rfl, hp⟩ := exists_of_takeLetter h
  simp [List.append_assoc, takeLetter_append_of_adj hp]

/-- A letter that can be taken from a concatenation but not from its front part commutes with
the front part and can be taken from the back part. -/
theorem takeLetter_append_eq_some {x : V × Bool} {u v w : List (V × Bool)}
    (h : takeLetter G x (u ++ v) = some w) (hu : takeLetter G x u = none) :
    (∀ y ∈ u, G.Adj y.1 x.1) ∧ ∃ v', takeLetter G x v = some v' ∧ w = u ++ v' := by
  induction u generalizing w with
  | nil => exact ⟨by simp, w, h, rfl⟩
  | cons y u ih =>
    have hyx : y ≠ x := by
      rintro rfl
      simp at hu
    obtain ⟨ha, t, ht, rfl⟩ := adj_of_takeLetter_cons hyx h
    rw [takeLetter_cons_of_adj ha, Option.map_eq_none_iff] at hu
    obtain ⟨h1, v', hv', rfl⟩ := ih ht hu
    exact ⟨by simpa [ha] using h1, v', hv', rfl⟩

/-- Two different letters that can both be brought to the front commute. -/
theorem adj_of_takeLetter {x y : V × Bool} (hne : x ≠ y) {w w₁ w₂ : List (V × Bool)}
    (hx : takeLetter G x w = some w₁) (hy : takeLetter G y w = some w₂) : G.Adj x.1 y.1 := by
  induction w generalizing w₁ w₂ with
  | nil => simp at hx
  | cons z w ih =>
    by_cases hzx : z = x
    · subst hzx
      exact (adj_of_takeLetter_cons hne hy).1
    · by_cases hzy : z = y
      · subst hzy
        exact (adj_of_takeLetter_cons hzx hx).1.symm
      · obtain ⟨-, v₁, h₁, -⟩ := adj_of_takeLetter_cons hzx hx
        obtain ⟨-, v₂, h₂, -⟩ := adj_of_takeLetter_cons hzy hy
        exact ih h₁ h₂

/-- Shuffled words offer the same letters, leaving shuffled remainders. -/
theorem Shuffle.takeLetter_rel {w w' : List (V × Bool)} (h : Shuffle G w w') (x : V × Bool) :
    Option.Rel (Shuffle G) (takeLetter G x w) (takeLetter G x w') := by
  induction h with
  | refl w =>
    cases takeLetter G x w with
    | none => exact .none
    | some v => exact .some (.refl v)
  | @cons y w w' hs ih =>
    by_cases hyx : y = x
    · subst hyx
      simpa using Option.Rel.some hs
    · by_cases ha : G.Adj y.1 x.1
      · rw [takeLetter_cons_of_adj ha, takeLetter_cons_of_adj ha]
        revert ih
        generalize takeLetter G x w = o
        generalize takeLetter G x w' = o'
        rintro (h | _)
        · exact .some (.cons y h)
        · exact .none
      · simp only [takeLetter, if_neg hyx, if_neg ha]
        exact .none
  | swap a b w hab =>
    by_cases hax : a = x
    · subst hax
      simpa [takeLetter_cons_of_adj hab.symm] using Option.Rel.some (Shuffle.refl (G := G) (b :: w))
    · by_cases hbx : b = x
      · subst hbx
        simpa [takeLetter_cons_of_adj hab] using Option.Rel.some (Shuffle.refl (G := G) (a :: w))
      · simp only [takeLetter, if_neg hax, if_neg hbx]
        cases takeLetter G x w <;> by_cases ha : G.Adj a.1 x.1 <;> by_cases hb : G.Adj b.1 x.1 <;>
          simp only [ha, hb, if_true, if_false, Option.map_none, Option.map_some] <;>
          first
            | exact .none
            | exact .some (.swap a b _ hab)
  | trans _ _ ih₁ ih₂ =>
    revert ih₁ ih₂
    generalize takeLetter G x _ = o₁
    generalize takeLetter G x _ = o₂
    generalize takeLetter G x _ = o₃
    rintro (h₁ | _) h₂
    · cases h₂ with
      | some h₂ => exact .some (h₁.trans h₂)
    · cases h₂
      exact .none

/-- Shuffled words refuse the same letters. -/
theorem Shuffle.takeLetter_eq_none {w w' : List (V × Bool)} (h : Shuffle G w w') {x : V × Bool}
    (hx : takeLetter G x w = none) : takeLetter G x w' = none := by
  have := h.takeLetter_rel x
  rw [hx] at this
  generalize takeLetter G x w' = o at this
  cases this
  rfl

/-- Shuffled words offer the same letters. -/
theorem Shuffle.takeLetter_eq_some {w w' v : List (V × Bool)} (h : Shuffle G w w') {x : V × Bool}
    (hx : takeLetter G x w = some v) : ∃ v', takeLetter G x w' = some v' ∧ Shuffle G v v' := by
  have := h.takeLetter_rel x
  rw [hx] at this
  generalize takeLetter G x w' = o at this
  cases this with
  | some h => exact ⟨_, rfl, h⟩

/-- A first letter can be cancelled from a shuffle. -/
theorem Shuffle.of_cons {x : V × Bool} {w w' : List (V × Bool)}
    (h : Shuffle G (x :: w) (x :: w')) : Shuffle G w w' := by
  obtain ⟨v, hv, hs⟩ := h.takeLetter_eq_some (takeLetter_cons_self x w)
  obtain rfl : w' = v := by simpa using hv
  exact hs

/-! ### Reduced words -/

variable (G) in
/-- A word is reduced when no letter can be brought next to its inverse. -/
def Reduced : List (V × Bool) → Prop
  | [] => True
  | x :: w => Reduced w ∧ takeLetter G (letterInv x) w = none

/-- The empty word is reduced. -/
@[simp] theorem reduced_nil : Reduced G ([] : List (V × Bool)) := trivial

/-- When a word with a first letter is reduced. -/
theorem reduced_cons {x : V × Bool} {w : List (V × Bool)} :
    Reduced G (x :: w) ↔ Reduced G w ∧ takeLetter G (letterInv x) w = none := Iff.rfl

/-- Shuffles keep reducedness. -/
theorem Shuffle.reduced_iff {w w' : List (V × Bool)} (h : Shuffle G w w') :
    Reduced G w ↔ Reduced G w' := by
  induction h with
  | refl w => rfl
  | cons x h ih =>
    rw [reduced_cons, reduced_cons, ih]
    exact and_congr_right fun _ => ⟨h.takeLetter_eq_none, h.symm.takeLetter_eq_none⟩
  | swap x y w hxy =>
    simp only [reduced_cons, takeLetter_cons_of_adj (x := letterInv x) (y := y) (w := w) hxy.symm,
      takeLetter_cons_of_adj (x := letterInv y) (y := x) (w := w) hxy, Option.map_eq_none_iff]
    tauto
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- What is left of a reduced word after taking a letter is reduced and does not offer the
inverse letter. -/
theorem Reduced.of_takeLetter {w w' : List (V × Bool)} (hw : Reduced G w) {x : V × Bool}
    (h : takeLetter G x w = some w') : Reduced G w' ∧ takeLetter G (letterInv x) w' = none :=
  reduced_cons.1 ((shuffle_of_takeLetter h).reduced_iff.1 hw)

/-- The back part of a reduced word is reduced. -/
theorem Reduced.of_append_right {u v : List (V × Bool)} (h : Reduced G (u ++ v)) :
    Reduced G v := by
  induction u with
  | nil => exact h
  | cons x u ih => exact ih h.1

/-- The front part of a reduced word is reduced. -/
theorem Reduced.of_append_left {u v : List (V × Bool)} (h : Reduced G (u ++ v)) :
    Reduced G u := by
  induction u with
  | nil => exact reduced_nil
  | cons x u ih =>
    refine reduced_cons.2 ⟨ih h.1, ?_⟩
    rcases e : takeLetter G (letterInv x) u with _ | u'
    · rfl
    · have h' : takeLetter G (letterInv x) (u ++ v) = none := h.2
      rw [takeLetter_append e v] at h'
      simp at h'

/-- A word that is not reduced has a letter and its inverse separated by letters that commute
with them. -/
theorem exists_of_not_reduced {w : List (V × Bool)} (h : ¬Reduced G w) :
    ∃ p x u q, w = p ++ x :: (u ++ letterInv x :: q) ∧ ∀ y ∈ u, G.Adj y.1 x.1 := by
  induction w with
  | nil => exact absurd reduced_nil h
  | cons x w ih =>
    by_cases hw : Reduced G w
    · have h' : takeLetter G (letterInv x) w ≠ none := fun e => h ⟨hw, e⟩
      obtain ⟨w', hw'⟩ := Option.ne_none_iff_exists'.1 h'
      obtain ⟨u, q, rfl, -, hu⟩ := exists_of_takeLetter hw'
      exact ⟨[], x, u, q, rfl, hu⟩
    · obtain ⟨p, y, u, q, rfl, hu⟩ := ih hw
      exact ⟨x :: p, y, u, q, rfl, hu⟩

/-- A reduced word has no letter and inverse separated by letters that commute with them. -/
theorem Reduced.not_pattern {p u q : List (V × Bool)} {x : V × Bool}
    (hu : ∀ y ∈ u, G.Adj y.1 x.1) :
    ¬Reduced G (p ++ x :: (u ++ letterInv x :: q)) := by
  intro h
  have h' := (reduced_cons.1 h.of_append_right).2
  rw [takeLetter_append_of_adj (x := letterInv x) hu] at h'
  simp at h'

/-! ### The action on the classes of reduced words -/

open scoped Classical in
variable (G) in
/-- Multiplication of a reduced word by a letter on the left. -/
noncomputable def pushLetter (x : V × Bool) (w : List (V × Bool)) : List (V × Bool) :=
  (takeLetter G (letterInv x) w).getD (x :: w)

/-- Pushing a letter that cancels. -/
theorem pushLetter_of_some {x : V × Bool} {w w' : List (V × Bool)}
    (h : takeLetter G (letterInv x) w = some w') : pushLetter G x w = w' := by
  simp [pushLetter, h]

/-- Pushing a letter that does not cancel. -/
theorem pushLetter_of_none {x : V × Bool} {w : List (V × Bool)}
    (h : takeLetter G (letterInv x) w = none) : pushLetter G x w = x :: w := by
  simp [pushLetter, h]

/-- Pushing keeps reducedness. -/
theorem Reduced.pushLetter {w : List (V × Bool)} (hw : Reduced G w) (x : V × Bool) :
    Reduced G (pushLetter G x w) := by
  rcases h : takeLetter G (letterInv x) w with _ | w'
  · rw [pushLetter_of_none h]
    exact ⟨hw, h⟩
  · rw [pushLetter_of_some h]
    exact (hw.of_takeLetter h).1

/-- Pushing respects shuffles. -/
theorem Shuffle.pushLetter {w w' : List (V × Bool)} (hs : Shuffle G w w') (x : V × Bool) :
    Shuffle G (pushLetter G x w) (pushLetter G x w') := by
  rcases h : takeLetter G (letterInv x) w with _ | v
  · rw [pushLetter_of_none h, pushLetter_of_none (hs.takeLetter_eq_none h)]
    exact .cons x hs
  · obtain ⟨v', hv', hvv'⟩ := hs.takeLetter_eq_some h
    rwa [pushLetter_of_some h, pushLetter_of_some hv']

/-- The multiplication by a letter is inverted by the inverse letter. -/
theorem pushLetter_inv {w : List (V × Bool)} (hw : Reduced G w) (x : V × Bool) :
    Shuffle G (pushLetter G (letterInv x) (pushLetter G x w)) w := by
  rcases h : takeLetter G (letterInv x) w with _ | w'
  · rw [pushLetter_of_none h, pushLetter_of_some (w' := w) (by simp)]
  · rw [pushLetter_of_some h, pushLetter_of_none (hw.of_takeLetter h).2]
    exact (shuffle_of_takeLetter h).symm

/-- The multiplications by commuting letters commute. -/
theorem pushLetter_comm {x y : V × Bool} (hxy : G.Adj x.1 y.1) (w : List (V × Bool)) :
    Shuffle G (pushLetter G x (pushLetter G y w)) (pushLetter G y (pushLetter G x w)) := by
  have hx' : G.Adj (letterInv x).1 (letterInv y).1 := hxy
  rcases hx : takeLetter G (letterInv x) w with _ | w₁ <;>
    rcases hy : takeLetter G (letterInv y) w with _ | w₂
  · rw [pushLetter_of_none hx, pushLetter_of_none hy,
      pushLetter_of_none (by rw [takeLetter_cons_of_adj (x := letterInv x) hxy.symm, hx]; rfl),
      pushLetter_of_none (by rw [takeLetter_cons_of_adj (x := letterInv y) hxy, hy]; rfl)]
    exact .swap x y w hxy
  · have hx₂ : takeLetter G (letterInv x) w₂ = none := by
      have := (shuffle_of_takeLetter hy).takeLetter_eq_none hx
      rwa [takeLetter_cons_of_adj hx'.symm, Option.map_eq_none_iff] at this
    rw [pushLetter_of_none hx, pushLetter_of_some hy, pushLetter_of_none hx₂,
      pushLetter_of_some (w' := x :: w₂) (by rw [takeLetter_cons_of_adj (x := letterInv y) hxy, hy]; rfl)]
  · have hy₁ : takeLetter G (letterInv y) w₁ = none := by
      have := (shuffle_of_takeLetter hx).takeLetter_eq_none hy
      rwa [takeLetter_cons_of_adj hx', Option.map_eq_none_iff] at this
    rw [pushLetter_of_none hy, pushLetter_of_some hx, pushLetter_of_none hy₁,
      pushLetter_of_some (w' := y :: w₁) (by rw [takeLetter_cons_of_adj (x := letterInv x) hxy.symm, hx]; rfl)]
  · obtain ⟨v, hv, hvv⟩ := (shuffle_of_takeLetter hx).takeLetter_eq_some hy
    rw [takeLetter_cons_of_adj hx', Option.map_eq_some_iff] at hv
    obtain ⟨w₁₂, h₁₂, rfl⟩ := hv
    obtain ⟨v', hv', hvv'⟩ := hvv.symm.takeLetter_eq_some (takeLetter_cons_self _ w₁₂)
    rw [pushLetter_of_some hx, pushLetter_of_some hy, pushLetter_of_some h₁₂,
      pushLetter_of_some hv']
    exact hvv'.symm

variable (G) in
/-- The classes of reduced words under shuffles. -/
def NormalForm : Type u :=
  Quot fun w w' : {w : List (V × Bool) // Reduced G w} => Shuffle G w.1 w'.1

/-- The class of a reduced word. -/
def NormalForm.mk (w : List (V × Bool)) (hw : Reduced G w) : NormalForm G := Quot.mk _ ⟨w, hw⟩

/-- Shuffled reduced words have the same class. -/
theorem NormalForm.sound {w w' : List (V × Bool)} (hw : Reduced G w) (hw' : Reduced G w')
    (h : Shuffle G w w') : NormalForm.mk w hw = NormalForm.mk w' hw' :=
  Quot.sound h

/-- Words of the same class differ by a shuffle. -/
theorem NormalForm.exact {w w' : List (V × Bool)} (hw : Reduced G w) (hw' : Reduced G w')
    (h : NormalForm.mk w hw = NormalForm.mk w' hw') : Shuffle G w w' := by
  have hE : Equivalence fun w w' : {w : List (V × Bool) // Reduced G w} =>
      Shuffle G w.1 w'.1 :=
    ⟨fun _ => .refl _, fun h => h.symm, fun h h' => h.trans h'⟩
  exact (hE.eqvGen_iff).1 (Quot.eqvGen_exact h)

/-- The multiplication of a class by a letter on the left. -/
noncomputable def NormalForm.push (x : V × Bool) : NormalForm G → NormalForm G :=
  Quot.map (fun w => ⟨pushLetter G x w.1, w.2.pushLetter x⟩) fun _ _ h => h.pushLetter x

/-- The multiplication by the inverse letter undoes that by the letter. -/
theorem NormalForm.push_letterInv (x : V × Bool) (q : NormalForm G) :
    NormalForm.push (letterInv x) (NormalForm.push x q) = q := by
  induction q using Quot.ind with
  | _ w => exact Quot.sound (pushLetter_inv w.2 x)

/-- The multiplication by a letter, as a permutation of the classes. -/
noncomputable def NormalForm.pushEquiv (x : V × Bool) : Equiv.Perm (NormalForm G) where
  toFun := NormalForm.push x
  invFun := NormalForm.push (letterInv x)
  left_inv := NormalForm.push_letterInv x
  right_inv q := by simpa using NormalForm.push_letterInv (letterInv x) q

variable (G) in
/-- The action of the group on the classes of reduced words. -/
noncomputable def normalFormHom : G.RightAngledArtinGroup →* Equiv.Perm (NormalForm G) :=
  PresentedGroup.toGroup (f := fun a => NormalForm.pushEquiv (a, true)) <| by
    rintro r ⟨a, b, hab, rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    have : NormalForm.pushEquiv (G := G) (a, true) * NormalForm.pushEquiv (b, true) =
        NormalForm.pushEquiv (b, true) * NormalForm.pushEquiv (a, true) := by
      refine Equiv.ext fun q => ?_
      induction q using Quot.ind with
      | _ w => exact Quot.sound (pushLetter_comm (x := (a, true)) (y := (b, true)) hab w.1)
    rw [this]
    simp

/-- A letter acts by multiplication. -/
theorem normalFormHom_letterVal (x : V × Bool) (q : NormalForm G) :
    normalFormHom G (letterVal G x) q = NormalForm.push x q := by
  have key : ∀ a, normalFormHom G (G.artinGenerator a) = NormalForm.pushEquiv (a, true) :=
    fun a => PresentedGroup.toGroup.of _
  rcases x with ⟨a, _ | _⟩
  · simp only [letterVal, Bool.false_eq_true, if_false, map_inv, key]
    rfl
  · simp only [letterVal, if_true, key]
    rfl

/-- A reduced word sends the empty class to its own class. -/
theorem normalFormHom_wordProd {w : List (V × Bool)} (hw : Reduced G w) :
    normalFormHom G (wordProd G w) (NormalForm.mk [] reduced_nil) = NormalForm.mk w hw := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [wordProd_cons, map_mul, Equiv.Perm.mul_apply, ih hw.1, normalFormHom_letterVal]
    exact congrArg (Quot.mk _) (Subtype.ext (pushLetter_of_none hw.2))

/-- **Normal forms.** Two reduced words have the same value exactly when they differ by a
shuffle. -/
theorem wordProd_eq_iff_shuffle {w w' : List (V × Bool)} (hw : Reduced G w)
    (hw' : Reduced G w') : wordProd G w = wordProd G w' ↔ Shuffle G w w' := by
  refine ⟨fun h => NormalForm.exact hw hw' ?_, Shuffle.wordProd_eq⟩
  rw [← normalFormHom_wordProd hw, ← normalFormHom_wordProd hw', h]

/-! ### Reduction of words -/

variable (G) in
/-- One step of reduction: interchange two adjacent commuting letters or delete two adjacent
inverse letters. -/
inductive ReduceStep : List (V × Bool) → List (V × Bool) → Prop
  | swap (p q : List (V × Bool)) (x y : V × Bool) : G.Adj x.1 y.1 →
      ReduceStep (p ++ x :: y :: q) (p ++ y :: x :: q)
  | cancel (p q : List (V × Bool)) (x : V × Bool) :
      ReduceStep (p ++ x :: letterInv x :: q) (p ++ q)

/-- A step keeps the value. -/
theorem ReduceStep.wordProd_eq {w w' : List (V × Bool)} (h : ReduceStep G w w') :
    wordProd G w = wordProd G w' := by
  cases h with
  | swap p q x y h => exact ((Shuffle.swap x y q h).append_left p).wordProd_eq
  | cancel p q x => simp

/-- A sequence of steps keeps the value. -/
theorem wordProd_eq_of_reflTransGen {w w' : List (V × Bool)}
    (h : Relation.ReflTransGen (ReduceStep G) w w') : wordProd G w = wordProd G w' := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans h.wordProd_eq

/-- A shuffle is a sequence of interchanges. -/
theorem Shuffle.reflTransGen {w w' : List (V × Bool)} (h : Shuffle G w w') :
    Relation.ReflTransGen (ReduceStep G) w w' := by
  suffices ∀ p, Relation.ReflTransGen (ReduceStep G) (p ++ w) (p ++ w') by simpa using this []
  induction h with
  | refl w => exact fun _ => .refl
  | @cons x w w' _ ih => exact fun p => by simpa using ih (p ++ [x])
  | swap x y w h => exact fun p => .single (.swap p w x y h)
  | trans _ _ ih₁ ih₂ => exact fun p => (ih₁ p).trans (ih₂ p)

/-- A letter and its inverse separated by commuting letters can be deleted in steps. -/
theorem reflTransGen_pattern {p u q : List (V × Bool)} {x : V × Bool}
    (hu : ∀ y ∈ u, G.Adj y.1 x.1) :
    Relation.ReflTransGen (ReduceStep G) (p ++ x :: (u ++ letterInv x :: q)) (p ++ (u ++ q)) := by
  have h : takeLetter G (letterInv x) (u ++ letterInv x :: q) = some (u ++ q) := by
    rw [takeLetter_append_of_adj (x := letterInv x) hu]
    simp
  exact (((shuffle_of_takeLetter h).cons x).append_left p).reflTransGen.tail (.cancel p _ x)

/-- Every word turns into a reduced word by interchanges and cancellations. -/
theorem exists_reduceStep (w : List (V × Bool)) :
    ∃ w', Relation.ReflTransGen (ReduceStep G) w w' ∧ Reduced G w' ∧
      w'.length ≤ w.length ∧ (¬Reduced G w → w'.length + 2 ≤ w.length) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hw : Reduced G w
    · exact ⟨w, .refl, hw, hn.le, fun h => absurd hw h⟩
    · obtain ⟨p, x, u, q, rfl, hu⟩ := exists_of_not_reduced hw
      simp only [List.length_append, List.length_cons] at hn
      obtain ⟨w', h₁, h₂, h₃, -⟩ := ih (p ++ (u ++ q)).length
        (by simp only [List.length_append]; omega) _ rfl
      simp only [List.length_append] at h₃
      exact ⟨w', (reflTransGen_pattern hu).trans h₁, h₂, by omega, fun _ => by omega⟩

/-- Every element is the value of some word. -/
theorem exists_wordProd_eq (g : G.RightAngledArtinGroup) : ∃ w, wordProd G w = g := by
  induction g using PresentedGroup.induction_on with
  | H z =>
    induction z using FreeGroup.induction_on with
    | C1 => exact ⟨[], (map_one _).symm⟩
    | of a => exact ⟨[(a, true)], List.prod_singleton⟩
    | inv_of a h =>
      obtain ⟨w, hw⟩ := h
      refine ⟨FreeGroup.invRev w, ?_⟩
      rw [wordProd_invRev, hw, map_inv]
      rfl
    | mul x y hx hy =>
      obtain ⟨w, hw⟩ := hx
      obtain ⟨w', hw'⟩ := hy
      refine ⟨w ++ w', ?_⟩
      rw [wordProd_append, hw, hw', map_mul]
      rfl

/-- Every element is the value of some reduced word. -/
theorem exists_reduced_wordProd_eq (g : G.RightAngledArtinGroup) :
    ∃ w, Reduced G w ∧ wordProd G w = g := by
  obtain ⟨w, rfl⟩ := exists_wordProd_eq g
  obtain ⟨w', h₁, h₂, -, -⟩ := exists_reduceStep (G := G) w
  exact ⟨w', h₂, (wordProd_eq_of_reflTransGen h₁).symm⟩

/-- A reduced word is no longer than any word with the same value. -/
theorem Reduced.length_le {w w' : List (V × Bool)} (hw : Reduced G w)
    (h : wordProd G w' = wordProd G w) : w.length ≤ w'.length := by
  obtain ⟨v, h₁, h₂, h₃, -⟩ := exists_reduceStep (G := G) w'
  have := (wordProd_eq_iff_shuffle h₂ hw).1 ((wordProd_eq_of_reflTransGen h₁).symm.trans h)
  rw [← this.length_eq]
  exact h₃

/-- The reduced words are the shortest words of their values. -/
theorem reduced_iff_forall_length_le {w : List (V × Bool)} :
    Reduced G w ↔ ∀ w', wordProd G w' = wordProd G w → w.length ≤ w'.length := by
  refine ⟨fun hw _ => hw.length_le, fun h => ?_⟩
  by_contra hw
  obtain ⟨v, h₁, -, -, h₄⟩ := exists_reduceStep (G := G) w
  have := h v (wordProd_eq_of_reflTransGen h₁).symm
  have := h₄ hw
  omega

/-- The inverse of a reduced word is reduced. -/
theorem Reduced.invRev {w : List (V × Bool)} (hw : Reduced G w) :
    Reduced G (FreeGroup.invRev w) := by
  rw [reduced_iff_forall_length_le]
  intro v hv
  have := hw.length_le (w' := FreeGroup.invRev v) (by rw [wordProd_invRev, hv, wordProd_invRev,
    inv_inv])
  simpa [FreeGroup.invRev_length] using this

end SimpleGraph.RightAngledArtinGroup
