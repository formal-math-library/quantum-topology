/-
Shortening a braid word by moves and sign changes.
-/
import Canon.Lemmas.LMOV.Cable.Basic
import Mathlib.Logic.Relation

/-!
# Descent

By moves that do not lengthen and changes of signs of letters a word on `k` positions either
becomes shorter, or uses its last letter `k - 2` at most once: between two neighbouring last
letters the segment uses the letter `k - 3` at most once, so they cancel or are braided.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Cable.exists_descent`.
-/

namespace LMOV.Cable

open Relation

variable {k : ℕ} {w w' : List (ℕ × Bool)}

theorem IsWordOn.append {u v : List (ℕ × Bool)} (hu : IsWordOn k u) (hv : IsWordOn k v) :
    IsWordOn k (u ++ v) :=
  List.forall_mem_append.2 ⟨hu, hv⟩

theorem IsWordOn.cons {l : ℕ × Bool} {v : List (ℕ × Bool)} (hl : l.1 + 1 < k)
    (hv : IsWordOn k v) : IsWordOn k (l :: v) :=
  List.forall_mem_cons.2 ⟨hl, hv⟩

theorem IsWordOn.mono {j : ℕ} (h : IsWordOn j w) (hjk : j ≤ k) : IsWordOn k w :=
  fun l hl => (h l hl).trans_le hjk

/-- Moves and sign changes do not lengthen a word. -/
theorem length_le_of_chain (h : ReflTransGen (fun a b => WordMove k a b ∨ SignFlip a b) w w') :
    w'.length ≤ w.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih =>
    rcases h with h | h <;> cases h <;> simp only [List.length_append, List.length_cons] at * <;>
      omega

/-- Moves and sign changes keep a word on its positions. -/
theorem IsWordOn.of_chain {j : ℕ}
    (h : ReflTransGen (fun a b => WordMove k a b ∨ SignFlip a b) w w') (hw : IsWordOn j w) :
    IsWordOn j w' := by
  induction h with
  | refl => exact hw
  | tail _ h ih =>
    rcases h with h | h <;> cases h <;>
      simp only [IsWordOn, List.forall_mem_append, List.forall_mem_cons] at * <;> tauto

/-- A chain between segments is a chain between the words with these segments. -/
theorem chain_append {j : ℕ} {a b : List (ℕ × Bool)} (u v : List (ℕ × Bool))
    (h : ReflTransGen (fun a b => WordMove j a b ∨ SignFlip a b) a b) :
    ReflTransGen (fun a b => WordMove k a b ∨ SignFlip a b) (u ++ (a ++ v)) (u ++ (b ++ v)) := by
  refine ReflTransGen.lift (fun c => u ++ (c ++ v)) (fun a b h => ?_) _ _ h
  rcases h with h | h <;> cases h <;>
    simp only [Function.onFun, List.append_assoc, List.cons_append]
  · simp only [← List.append_assoc u]; exact .inl (.comm _ _ _ _ ‹_›)
  · simp only [← List.append_assoc u]; exact .inl (.braid ..)
  · simp only [← List.append_assoc u]; exact .inl (.braid_symm ..)
  · simp only [← List.append_assoc u]; exact .inl (.cancel ..)
  · simp only [← List.append_assoc u]; exact .inr (.flip ..)

/-- A letter slides through a segment of distant letters in both directions. -/
theorem chain_slide (u r : List (ℕ × Bool)) (l : ℕ × Bool) {v : List (ℕ × Bool)}
    (h : ∀ m ∈ v, m.1 + 2 ≤ l.1) :
    ReflTransGen (fun a b => WordMove k a b ∨ SignFlip a b) (u ++ l :: (v ++ r))
        (u ++ (v ++ l :: r)) ∧
      ReflTransGen (fun a b => WordMove k a b ∨ SignFlip a b) (u ++ (v ++ l :: r))
        (u ++ l :: (v ++ r)) := by
  induction v generalizing u with
  | nil => exact ⟨.refl, .refl⟩
  | cons m v ih =>
    have hm := h m (List.mem_cons_self ..)
    obtain ⟨h₁, h₂⟩ := ih (u ++ [m]) fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    simp only [List.append_assoc, List.singleton_append] at h₁ h₂
    exact ⟨(ReflTransGen.single (.inl (.comm u (v ++ r) l m (.inr hm)))).trans h₁,
      h₂.tail (.inl (.comm u (v ++ r) m l (.inl hm)))⟩

/-- The sign of a letter may be chosen. -/
theorem chain_sign (u v : List (ℕ × Bool)) (i : ℕ) (b c : Bool) :
    ReflTransGen (fun a b => WordMove k a b ∨ SignFlip a b) (u ++ (i, b) :: v)
      (u ++ (i, c) :: v) := by
  rcases eq_or_ne b c with rfl | h
  · exact .refl
  · obtain rfl : c = !b := by cases b <;> cases c <;> simp at h ⊢
    exact .single (.inr (.flip u v i b))

/-- A word on `j + 2` positions without its last letter, or split at the first one. -/
theorem exists_split_last {j : ℕ} : ∀ {w : List (ℕ × Bool)}, IsWordOn (j + 2) w →
    IsWordOn (j + 1) w ∨ ∃ u b r, w = u ++ (j, b) :: r ∧ IsWordOn (j + 1) u ∧ IsWordOn (j + 2) r
  | [], _ => .inl (by simp [IsWordOn])
  | (i, b) :: w, h => by
    obtain ⟨hi, hw⟩ := List.forall_mem_cons.1 h
    rcases eq_or_ne i j with rfl | hij
    · exact .inr ⟨[], b, w, rfl, by simp [IsWordOn], hw⟩
    have hi' : i + 1 < j + 1 := by simp only at hi; omega
    rcases exists_split_last hw with h' | ⟨u, c, r, rfl, hu, hr⟩
    · exact .inl (IsWordOn.cons hi' h')
    · exact .inr ⟨(i, b) :: u, c, r, rfl, IsWordOn.cons hi' hu, hr⟩

/-- **Descent.**  By moves and sign changes a word on `k` positions becomes shorter, or a word
without the letter `k - 2`, or one with this letter exactly once. -/
theorem exists_descent (hw : IsWordOn k w) :
    ∃ w', ReflTransGen (fun a b => WordMove k a b ∨ SignFlip a b) w w' ∧ IsWordOn k w' ∧
      (w'.length < w.length ∨ IsWordOn (k - 1) w' ∨
        ∃ u b v, w' = u ++ (k - 2, b) :: v ∧ IsWordOn (k - 1) u ∧ IsWordOn (k - 1) v) := by
  induction k generalizing w with
  | zero => exact ⟨w, .refl, hw, .inr (.inl hw)⟩
  | succ k ih =>
    rcases k with _ | j
    · exact ⟨w, .refl, hw, .inr (.inl fun l hl => by have := hw l hl; omega)⟩
    simp only [show j + 1 + 1 - 1 = j + 1 from rfl, show j + 1 + 1 - 2 = j from rfl]
    rcases exists_split_last hw with h | ⟨u, b, r, rfl, hu, hr⟩
    · exact ⟨w, .refl, hw, .inr (.inl h)⟩
    -- induction on the part after the first last letter
    induction hn : r.length using Nat.strong_induction_on generalizing u b r with
    | _ n ihr =>
      subst hn
      rcases exists_split_last hr with hlow | ⟨v, c, r', rfl, hv, hr'⟩
      · exact ⟨_, .refl, hw, .inr (.inr ⟨u, b, r, rfl, hu, hlow⟩)⟩
      obtain ⟨v', hvv, hv', hcase⟩ := ih hv
      have hlen := length_le_of_chain hvv
      have hbase : ReflTransGen (fun a b => WordMove (j + 1 + 1) a b ∨ SignFlip a b)
          (u ++ (j, b) :: (v ++ (j, c) :: r')) (u ++ (j, b) :: (v' ++ (j, c) :: r')) := by
        simpa using chain_append (u ++ [(j, b)]) ((j, c) :: r') hvv
      rcases hcase with hshort | hlow | ⟨v₁, d, v₂, rfl, hv₁, hv₂⟩
      · refine ⟨_, hbase, hw.of_chain hbase, .inl ?_⟩
        simp only [List.length_append, List.length_cons]
        omega
      · -- the two letters meet and cancel
        have hfar : ∀ m ∈ v', m.1 + 2 ≤ j := fun m hm => by
          have := hlow m hm
          omega
        have h : ReflTransGen (fun a b => WordMove (j + 1 + 1) a b ∨ SignFlip a b)
            (u ++ (j, b) :: (v ++ (j, c) :: r')) (u ++ v' ++ r') := by
          refine hbase.trans ((chain_slide u ((j, c) :: r') (j, b) hfar).1.trans ?_)
          rw [← List.append_assoc]
          refine ReflTransGen.trans ?_
            (.single (.inl (.cancel (u ++ v') r' j b)))
          simpa using chain_sign (u ++ v' ++ [(j, b)]) r' j c (!b)
        refine ⟨_, h, hw.of_chain h, .inl ?_⟩
        simp only [List.length_append, List.length_cons]
        omega
      · -- braid the two letters over the middle one
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := by
          rcases j with _ | i
          · have := (List.forall_mem_cons.1 (List.forall_mem_append.1 hv').2).1
            omega
          · exact ⟨i, rfl⟩
        simp only [show i + 1 + 1 - 1 = i + 1 from rfl, show i + 1 + 1 - 2 = i from rfl] at *
        have hfar₁ : ∀ m ∈ v₁, m.1 + 2 ≤ i + 1 := fun m hm => by have := hv₁ m hm; omega
        have hfar₂ : ∀ m ∈ v₂, m.1 + 2 ≤ i + 1 := fun m hm => by have := hv₂ m hm; omega
        have h : ReflTransGen (fun a b => WordMove (i + 1 + 1 + 1) a b ∨ SignFlip a b)
            (u ++ (i + 1, b) :: (v ++ (i + 1, c) :: r'))
            ((u ++ v₁ ++ [(i, b)]) ++ (i + 1, b) :: ((i, b) :: v₂ ++ r')) := by
          simp only [List.append_assoc, List.cons_append] at hbase
          refine hbase.trans
            ((chain_slide u ((i, d) :: (v₂ ++ (i + 1, c) :: r')) (i + 1, b) hfar₁).1.trans ?_)
          rw [← List.append_assoc]
          refine (?_ : ReflTransGen _ _ _).trans (b := u ++ v₁ ++ (i + 1, b) :: (i, b) ::
            (i + 1, b) :: (v₂ ++ r')) ?_
          · refine ReflTransGen.trans (b := u ++ v₁ ++ (i + 1, b) :: (i, b) ::
              (v₂ ++ (i + 1, c) :: r')) ?_ ?_
            · simpa using chain_sign (u ++ v₁ ++ [(i + 1, b)]) (v₂ ++ (i + 1, c) :: r') i d b
            · refine ReflTransGen.trans (b := u ++ v₁ ++ (i + 1, b) :: (i, b) ::
                (i + 1, c) :: (v₂ ++ r')) ?_ ?_
              · simpa using (chain_slide (u ++ v₁ ++ [(i + 1, b), (i, b)]) r' (i + 1, c) hfar₂).2
              · simpa using chain_sign (u ++ v₁ ++ [(i + 1, b), (i, b)]) (v₂ ++ r') (i + 1) c b
          · simpa using ReflTransGen.single (r := fun a b => WordMove (i + 1 + 1 + 1) a b ∨
              SignFlip a b) (.inl (.braid_symm (u ++ v₁) (v₂ ++ r') i b))
        have hw' := hw.of_chain h
        have hparts := List.forall_mem_append.1 hw'
        obtain ⟨w', h', hw'', hgood⟩ := ihr _ (by
            simp only [List.length_append, List.length_cons] at hlen ⊢; omega)
          (u ++ v₁ ++ [(i, b)]) b ((i, b) :: v₂ ++ r') hw'
          (.append (.append hu (hv₁.mono (Nat.le_succ _)))
            (.cons (Nat.lt_succ_self _) (by simp [IsWordOn])))
          (List.forall_mem_cons.1 hparts.2).2 rfl
        refine ⟨w', h.trans h', hw'', hgood.imp_left fun hlt => ?_⟩
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen hlt ⊢
        omega

end LMOV.Cable
