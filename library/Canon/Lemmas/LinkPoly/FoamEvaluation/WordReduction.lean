/-
An induction principle for closed positive words in the generators of the symmetric group.
-/
import Mathlib.Data.List.Basic
import Mathlib.Order.Basic
import Mathlib.Data.List.Count
import Mathlib.Logic.Relation

/-!
# Reduction of closed positive words

A word in the letters `0, …, k - 2` stands for a web that winds around an axis on `k` strands,
the letter `a` for a thick edge between the strands `a` and `a + 1`.  Such a word can be reduced
to the empty words by removing an outermost strand, removing the only letter at the outermost
strand, rotating, exchanging distant letters, removing one of two equal neighbours and the braid
relation up to the two shorter words.

* `GlFoam.WordMove`: exchanges of distant letters and braid moves inside a word.
* `GlFoam.exists_wordMove_double_or_count_le_one`: every word is joined by moves to one with two
  equal neighbours or with at most one letter at the outermost strand.
* `GlFoam.positiveWord_induction`: the induction principle.
-/

namespace GlFoam

/-- Two neighbouring distant letters are exchanged, or `a b a` is replaced by `b a b` for
neighbouring strands `a` and `b`. -/
inductive WordMove : List ℕ → List ℕ → Prop
  | comm (u v : List ℕ) {a b : ℕ} (h : a + 1 < b ∨ b + 1 < a) :
      WordMove (u ++ a :: b :: v) (u ++ b :: a :: v)
  | braid (u v : List ℕ) {a b : ℕ} (h : a + 1 = b ∨ b + 1 = a) :
      WordMove (u ++ a :: b :: a :: v) (u ++ b :: a :: b :: v)

namespace WordMove

/-- Word moves are symmetric. -/
theorem symm {w w' : List ℕ} (h : WordMove w w') : WordMove w' w := by
  cases h with
  | comm u v h => exact comm u v h.symm
  | braid u v h => exact braid u v h.symm

/-- A word move keeps the length. -/
theorem length_eq {w w' : List ℕ} (h : WordMove w w') : w.length = w'.length := by
  cases h <;> simp

/-- A word move keeps the set of letters. -/
theorem mem_iff {w w' : List ℕ} (h : WordMove w w') {x : ℕ} : x ∈ w ↔ x ∈ w' := by
  cases h <;> simp <;> tauto

/-- A word move may be applied inside a longer word. -/
theorem context {w w' : List ℕ} (h : WordMove w w') (a b : List ℕ) :
    WordMove (a ++ w ++ b) (a ++ w' ++ b) := by
  cases h with
  | comm u v h => simpa [List.append_assoc] using comm (a ++ u) (v ++ b) h
  | braid u v h => simpa [List.append_assoc] using braid (a ++ u) (v ++ b) h

end WordMove

open Relation

/-- A sequence of word moves keeps the set of letters. -/
theorem reflTransGen_wordMove_mem_iff {w w' : List ℕ} (h : ReflTransGen WordMove w w') {x : ℕ} :
    x ∈ w ↔ x ∈ w' := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans h.mem_iff

/-- A sequence of word moves keeps the length. -/
theorem reflTransGen_wordMove_length_eq {w w' : List ℕ} (h : ReflTransGen WordMove w w') :
    w.length = w'.length := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans h.length_eq

/-- A sequence of word moves may be applied inside a longer word. -/
theorem reflTransGen_wordMove_context {w w' : List ℕ} (h : ReflTransGen WordMove w w')
    (a b : List ℕ) : ReflTransGen WordMove (a ++ w ++ b) (a ++ w' ++ b) :=
  h.lift (fun w => a ++ w ++ b) fun _ _ h => h.context a b

/-- A sequence of word moves can be reversed. -/
theorem reflTransGen_wordMove_symm {w w' : List ℕ} (h : ReflTransGen WordMove w w') :
    ReflTransGen WordMove w' w := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ReflTransGen.head h.symm ih

/-- A letter moves to the right past distant letters. -/
theorem wordMove_slide {t : ℕ} :
    ∀ u : List ℕ, (∀ x ∈ u, x + 1 < t ∨ t + 1 < x) →
      ReflTransGen WordMove (t :: u) (u ++ [t])
  | [], _ => .refl
  | x :: u, h => by
    refine ReflTransGen.head (WordMove.comm [] u (h x (by simp)).symm) ?_
    simpa using reflTransGen_wordMove_context
      (wordMove_slide u fun y hy => h y (List.mem_cons_of_mem x hy)) [x] []

/-- Every word in the letters up to `t` is joined by moves to one with two equal neighbours or
with at most one letter `t`. -/
theorem exists_wordMove_double_or_count_le_one (t : ℕ) (w : List ℕ) (hw : ∀ x ∈ w, x ≤ t) :
    ∃ w', ReflTransGen WordMove w w' ∧
      ((∃ u v a, w' = u ++ a :: a :: v) ∨ w'.count t ≤ 1) := by
  induction t using Nat.strongRecOn generalizing w with
  | _ t iht =>
    induction hn : w.count t using Nat.strongRecOn generalizing w with
    | _ n ihn =>
      by_cases hn1 : w.count t ≤ 1
      · exact ⟨w, .refl, .inr hn1⟩
      obtain ⟨a, r, rfl, har⟩ : ∃ a r, w = a ++ t :: r ∧ t ∉ a := by
        exact List.eq_append_cons_of_mem (List.count_pos_iff.1 (by omega))
      have hr : t ∈ r := by
        refine List.count_pos_iff.1 ?_
        simp [List.count_eq_zero.2 har] at hn1
        omega
      obtain ⟨u, b, rfl, hu⟩ : ∃ u b, r = u ++ t :: b ∧ t ∉ u :=
        List.eq_append_cons_of_mem hr
      have hlt : ∀ x ∈ u, x < t := fun x hx => Nat.lt_of_le_of_ne
        (hw x (List.mem_append_right a (List.mem_cons_of_mem t (List.mem_append_left _ hx))))
        fun e => hu (e ▸ hx)
      rcases t with _ | s
      · obtain rfl : u = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
          simpa using hlt x hx
        exact ⟨_, .refl, .inl ⟨a, b, 0, rfl⟩⟩
      obtain ⟨u', hmove, hu'⟩ := iht s (by omega) u fun x hx => Nat.lt_succ_iff.1 (hlt x hx)
      have hlt' : ∀ x ∈ u', x < s + 1 := fun x hx =>
        hlt x ((reflTransGen_wordMove_mem_iff hmove).2 hx)
      have h1 : ReflTransGen WordMove (a ++ (s + 1) :: (u ++ (s + 1) :: b))
          (a ++ (s + 1) :: (u' ++ (s + 1) :: b)) := by
        simpa using reflTransGen_wordMove_context hmove (a ++ [s + 1]) ((s + 1) :: b)
      rcases hu' with ⟨p, q, y, rfl⟩ | hc
      · exact ⟨_, h1, .inl ⟨a ++ (s + 1) :: p, q ++ (s + 1) :: b, y, by simp⟩⟩
      by_cases hs : s ∈ u'
      · obtain ⟨p, q, rfl, hp⟩ := List.eq_append_cons_of_mem hs
        have hq : s ∉ q := fun hq => by
          have := List.count_pos_iff.2 hq
          simp at hc
          omega
        have far : ∀ x ∈ p ++ q, x + 1 < s + 1 := fun x hx => by
          have h := hlt' x (by simp at hx ⊢; tauto)
          have : x ≠ s := fun e => by simp at hx; subst e; tauto
          omega
        have h2 : ReflTransGen WordMove (a ++ (s + 1) :: (p ++ s :: q ++ (s + 1) :: b))
            (a ++ p ++ (s + 1) :: s :: (q ++ (s + 1) :: b)) := by
          simpa using reflTransGen_wordMove_context
            (wordMove_slide (t := s + 1) p fun x hx => .inl (far x (by simp [hx])))
            a (s :: q ++ (s + 1) :: b)
        have h3 : ReflTransGen WordMove (a ++ p ++ (s + 1) :: s :: (q ++ (s + 1) :: b))
            (a ++ p ++ (s + 1) :: s :: (s + 1) :: (q ++ b)) := by
          have h := wordMove_slide (t := s + 1) q fun x hx => .inl (far x (by simp [hx]))
          simpa using reflTransGen_wordMove_context
            (reflTransGen_wordMove_symm h)
            (a ++ p ++ [s + 1, s]) b
        have h4 : WordMove (a ++ p ++ (s + 1) :: s :: (s + 1) :: (q ++ b))
            (a ++ p ++ s :: (s + 1) :: s :: (q ++ b)) :=
          WordMove.braid (a ++ p) (q ++ b) (.inr rfl)
        have all : ReflTransGen WordMove (a ++ (s + 1) :: (u ++ (s + 1) :: b))
            (a ++ p ++ s :: (s + 1) :: s :: (q ++ b)) := ((h1.trans h2).trans h3).tail h4
        have hcount : (a ++ p ++ s :: (s + 1) :: s :: (q ++ b)).count (s + 1) < n := by
          have hp' : p.count (s + 1) = 0 := List.count_eq_zero.2 fun h =>
            Nat.lt_irrefl _ (hlt' (s + 1) (by simp [h]))
          have hq' : q.count (s + 1) = 0 := List.count_eq_zero.2 fun h =>
            Nat.lt_irrefl _ (hlt' (s + 1) (by simp [h]))
          subst hn
          simp [hp', hq', List.count_eq_zero.2 har, List.count_eq_zero.2 hu]
        obtain ⟨w', hw', hres⟩ := ihn _ hcount _
          (fun x hx => hw x ((reflTransGen_wordMove_mem_iff all).2 hx)) rfl
        exact ⟨w', all.trans hw', hres⟩
      · refine ⟨_, h1.trans ?_, .inl ⟨a ++ u', b, s + 1, rfl⟩⟩
        simpa using reflTransGen_wordMove_context
          (wordMove_slide (t := s + 1) u' fun x hx => .inl (by
            have := hlt' x hx
            have : x ≠ s := fun e => hs (e ▸ hx)
            omega)) a ((s + 1) :: b)

/-- Induction on closed positive words.  The rules act at the front of a word, which may be
rotated. -/
theorem positiveWord_induction {P : ℕ → List ℕ → Prop} (base : ∀ k, k ≤ 1 → P k [])
    (addStrand : ∀ k w, (∀ x ∈ w, x + 1 < k) → P k w → P (k + 1) w)
    (markov : ∀ k w, (∀ x ∈ w, x + 1 < k + 1) → P (k + 1) w → P (k + 2) (k :: w))
    (rotate : ∀ k a w, (∀ x ∈ a :: w, x + 1 < k) → P k (a :: w) → P k (w ++ [a]))
    (comm : ∀ k a b w, (∀ x ∈ a :: b :: w, x + 1 < k) → (a + 1 < b ∨ b + 1 < a) →
      P k (a :: b :: w) → P k (b :: a :: w))
    (double : ∀ k a w, (∀ x ∈ a :: w, x + 1 < k) → P k (a :: w) → P k (a :: a :: w))
    (braid : ∀ k a b w, (∀ x ∈ a :: b :: w, x + 1 < k) → (a + 1 = b ∨ b + 1 = a) →
      P k (a :: w) → P k (b :: w) → P k (a :: b :: a :: w) → P k (b :: a :: b :: w))
    (k : ℕ) (w : List ℕ) (hw : ∀ x ∈ w, x + 1 < k) : P k w := by
  have turn : ∀ k u v, (∀ x ∈ u ++ v, x + 1 < k) → P k (u ++ v) → P k (v ++ u) := by
    intro k u
    induction u with
    | nil => simp
    | cons a u ih =>
      intro v hb h
      have h' := rotate k a (u ++ v) hb h
      rw [List.append_assoc] at h'
      simpa using ih (v ++ [a]) (fun x hx => hb x (by simp at hx ⊢; tauto)) h'
  induction k using Nat.strongRecOn generalizing w with
  | _ k ihk =>
    induction hn : w.length using Nat.strongRecOn generalizing w with
    | _ n ihn =>
      subst hn
      by_cases hk : k ≤ 1
      · obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
          have := hw x hx
          omega
        exact base k hk
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      obtain ⟨w', hmove, hred⟩ := exists_wordMove_double_or_count_le_one k w fun x hx => by
        have := hw x hx
        omega
      have back : P (k + 2) w' → P (k + 2) w := by
        clear hred
        induction hmove with
        | refl => exact id
        | @tail p q hpq hstep ih =>
          refine fun hq => ih ?_
          have hlen : q.length = w.length :=
            (reflTransGen_wordMove_length_eq (hpq.tail hstep)).symm
          have hq' : ∀ x ∈ q, x + 1 < k + 2 := fun x hx =>
            hw x ((reflTransGen_wordMove_mem_iff (hpq.tail hstep)).2 hx)
          cases hstep with
          | @comm u v a b h =>
            refine turn _ (a :: b :: v) u (fun x hx => hq' x (by simp at hx ⊢; tauto)) ?_
            exact comm _ b a (v ++ u) (fun x hx => hq' x (by simp at hx ⊢; tauto)) h.symm
              (turn _ u (b :: a :: v) hq' hq)
          | @braid u v a b h =>
            refine turn _ (a :: b :: a :: v) u (fun x hx => hq' x (by simp at hx ⊢; tauto)) ?_
            refine braid _ b a (v ++ u) (fun x hx => hq' x (by simp at hx ⊢; tauto)) h.symm
              ?_ ?_ (turn _ u (b :: a :: b :: v) hq' hq) <;>
            · refine ihn _ ?_ _ (fun x hx => hq' x (by simp at hx ⊢; tauto)) rfl
              simp at hlen ⊢
              omega
      refine back ?_
      have hw' : ∀ x ∈ w', x + 1 < k + 2 := fun x hx =>
        hw x ((reflTransGen_wordMove_mem_iff hmove).2 hx)
      have hlen : w'.length = w.length := (reflTransGen_wordMove_length_eq hmove).symm
      rcases hred with ⟨u, v, a, rfl⟩ | hc
      · refine turn _ (a :: a :: v) u (fun x hx => hw' x (by simp at hx ⊢; tauto)) ?_
        refine double _ a (v ++ u) (fun x hx => hw' x (by simp at hx ⊢; tauto)) ?_
        refine ihn _ ?_ _ (fun x hx => hw' x (by simp at hx ⊢; tauto)) rfl
        simp at hlen ⊢
        omega
      have small : ∀ x ∈ w', x ≠ k → x + 1 < k + 1 := fun x hx hxk => by
        have := hw' x hx
        omega
      by_cases hmem : k ∈ w'
      · obtain ⟨u, v, rfl, hu⟩ := List.eq_append_cons_of_mem hmem
        have hv : k ∉ v := fun hv => by
          have := List.count_pos_iff.2 hv
          simp at hc
          omega
        have hvu : ∀ x ∈ v ++ u, x + 1 < k + 1 := fun x hx =>
          small x (by simp at hx ⊢; tauto) fun e => by simp at hx hu; subst e; tauto
        exact turn _ (k :: v) u (fun x hx => hw' x (by simp at hx ⊢; tauto))
          (markov k (v ++ u) hvu (ihk (k + 1) (by omega) _ hvu))
      · have hs : ∀ x ∈ w', x + 1 < k + 1 := fun x hx => small x hx fun e => hmem (e ▸ hx)
        exact addStrand _ _ hs (ihk (k + 1) (by omega) w' hs)

end GlFoam
