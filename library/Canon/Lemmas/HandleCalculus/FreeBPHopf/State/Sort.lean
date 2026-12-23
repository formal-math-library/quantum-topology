/-
Sorting a layout by exchanges of neighbouring heights.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Chord
import Mathlib.Data.List.Perm.Basic

/-!
# Coherence of height exchanges

Insertion sort of a layout with respect to a key composes exchanges.  When the exchanges are
involutive, commute far apart and satisfy the braid relation, sorting forgets any exchange made
before it, so layouts related by exchanges have one normal form for every key.

* `HandleCalculus.FreeBP.SwapData.sort`: the sorted layout with its element.
* `HandleCalculus.FreeBP.SwapData.sort_exchange`: sorting forgets an exchange.
* `HandleCalculus.FreeBP.SwapData.moves_sort`: sorting only exchanges pairs that are out of order.
-/

namespace HandleCalculus.FreeBP

/-- A layout with its element. -/
abbrev Raw (E : Type*) : Type _ := List Chord × E

namespace SwapData

variable {E : Type*} (S : SwapData E) (key : Chord → ℕ)

/-- The chord `a` in place `k`, above the places of `t`, descends until its key fits. -/
def ins : ℕ → Chord → List Chord → E → Raw E
  | _, a, [], x => ([a], x)
  | k, a, b :: t, x =>
    if key b < key a then
      (b :: (ins (k + 1) a t (S.swap a b k x)).1, (ins (k + 1) a t (S.swap a b k x)).2)
    else (a :: b :: t, x)

/-- The sorted form of a layout whose first chord is in place `k`. -/
def sort : ℕ → List Chord → E → Raw E
  | _, [], x => ([], x)
  | k, a :: t, x => S.ins key k a (sort (k + 1) t x).1 (sort (k + 1) t x).2

/-- An insertion only reorders the chords. -/
theorem ins_perm : ∀ (k : ℕ) (a : Chord) (t : List Chord) (x : E),
    (S.ins key k a t x).1.Perm (a :: t)
  | _, _, [], _ => List.Perm.refl _
  | k, a, b :: t, x => by
    unfold ins
    split
    · exact ((ins_perm (k + 1) a t _).cons b).trans (List.Perm.swap a b t)
    · exact List.Perm.refl _

/-- An insertion keeps the number of factors. -/
theorem ins_len : ∀ (k : ℕ) (a : Chord) (t : List Chord) (x : E),
    S.len (S.ins key k a t x).2 = S.len x
  | _, _, [], _ => rfl
  | k, a, b :: t, x => by
    unfold ins
    split
    · exact (ins_len (k + 1) a t _).trans (S.len_swap a b k x)
    · rfl

/-- Sorting only reorders the chords. -/
theorem sort_perm : ∀ (k : ℕ) (l : List Chord) (x : E), (S.sort key k l x).1.Perm l
  | _, [], _ => List.Perm.refl _
  | k, a :: t, x => (S.ins_perm key k a _ _).trans ((sort_perm (k + 1) t x).cons a)

/-- Sorting keeps the number of factors. -/
theorem sort_len : ∀ (k : ℕ) (l : List Chord) (x : E), S.len (S.sort key k l x).2 = S.len x
  | _, [], _ => rfl
  | k, a :: t, x => (S.ins_len key k a _ _).trans (sort_len (k + 1) t x)

/-- A layout without its top chord is a layout. -/
theorem good_tail {a : Chord} {t : List Chord} (h : Good (a :: t)) : Good t :=
  ⟨fun u hu => h.lt u (List.mem_cons_of_mem a hu), (List.pairwise_cons.1 h.apart).2⟩

/-- A layout without its second chord is a layout. -/
theorem good_skip {a c : Chord} {t : List Chord} (h : Good (a :: c :: t)) : Good (a :: t) :=
  good_tail (h.of_perm (List.Perm.swap c a t))

/-- The two top chords of a layout form a pair. -/
theorem good_head {a c : Chord} {t : List Chord} (h : Good (a :: c :: t)) : IsPair a c :=
  ⟨h.lt a (by simp), h.lt c (by simp), (List.pairwise_cons.1 h.apart).1 c (by simp)⟩

/-- An exchange far above commutes with an insertion. -/
theorem ins_swap : ∀ {u v : Chord} {j k : ℕ} {a : Chord} {t : List Chord} {x : E},
    IsPair u v → j + 2 ≤ k → Good (a :: t) → k + 1 + t.length ≤ S.len x →
    S.ins key k a t (S.swap u v j x) =
      ((S.ins key k a t x).1, S.swap u v j (S.ins key k a t x).2)
  | u, v, j, k, a, [], x => fun _ _ _ _ => rfl
  | u, v, j, k, a, c :: t, x => fun huv hjk hg hlen => by
    simp only [List.length_cons] at hlen
    by_cases hc : key c < key a
    · have e := ins_swap (x := S.swap a c k x) huv (show j + 2 ≤ k + 1 by omega) (good_skip hg)
        (by rw [S.len_swap]; omega)
      simp only [ins, if_pos hc]
      rw [← S.swap_far huv (good_head hg) hjk (by omega), e]
    · simp only [ins, if_neg hc]

/-- An exchange far above commutes with sorting. -/
theorem sort_swap : ∀ {u v : Chord} {j k : ℕ} {l : List Chord} {x : E},
    IsPair u v → j + 2 ≤ k → Good l → k + l.length ≤ S.len x →
    S.sort key k l (S.swap u v j x) =
      ((S.sort key k l x).1, S.swap u v j (S.sort key k l x).2)
  | u, v, j, k, [], x => fun _ _ _ _ => rfl
  | u, v, j, k, a :: t, x => fun huv hjk hg hlen => by
    simp only [List.length_cons] at hlen
    simp only [sort]
    rw [sort_swap huv (show j + 2 ≤ k + 1 by omega) (good_tail hg) (by omega)]
    have hp := S.sort_perm key (k + 1) t x
    exact S.ins_swap key huv hjk (hg.of_perm (hp.symm.cons a))
      (by rw [S.sort_len, hp.length_eq]; omega)

/-- An inserted chord passes a chord of smaller key. -/
theorem ins_cons_pos {k : ℕ} {a c : Chord} {t : List Chord} {x : E} (h : key c < key a) :
    S.ins key k a (c :: t) x =
      (c :: (S.ins key (k + 1) a t (S.swap a c k x)).1,
        (S.ins key (k + 1) a t (S.swap a c k x)).2) :=
  if_pos h

/-- An inserted chord stops above a chord of larger key. -/
theorem ins_cons_neg {k : ℕ} {a c : Chord} {t : List Chord} {x : E} (h : ¬ key c < key a) :
    S.ins key k a (c :: t) x = (a :: c :: t, x) :=
  if_neg h

/-- Two insertions absorb an exchange of the inserted chords. -/
theorem ins_ins : ∀ {k : ℕ} {a b : Chord} {t : List Chord} {x : E},
    Good (a :: b :: t) → k + 2 + t.length ≤ S.len x →
    (∀ u ∈ a :: b :: t, ∀ v ∈ a :: b :: t, key u = key v → u = v) →
    S.ins key k b (S.ins key (k + 1) a t (S.swap a b k x)).1
        (S.ins key (k + 1) a t (S.swap a b k x)).2 =
      S.ins key k a (S.ins key (k + 1) b t x).1 (S.ins key (k + 1) b t x).2
  | k, a, b, [], x => fun hg hlen hkey => by
    simp only [List.length_nil] at hlen
    have hab := good_head hg
    have hne : key a ≠ key b := fun e =>
      hab.apart.ne (hkey a (by simp) b (by simp) e)
    rcases lt_or_gt_of_ne hne with h | h
    · simp only [ins, if_pos h, if_neg (show ¬ _ from Nat.lt_asymm h)]
      rw [S.swap_swap hab (by omega)]
    · simp only [ins, if_pos h, if_neg (show ¬ _ from Nat.lt_asymm h)]
  | k, a, b, c :: t, x => fun hg hlen hkey => by
    simp only [List.length_cons] at hlen
    have hab := good_head hg
    have hbc := good_head (good_tail hg)
    have hac := good_head (good_skip hg)
    have hne : key a ≠ key b := fun e =>
      hab.apart.ne (hkey a (by simp) b (by simp) e)
    have hgat : Good (a :: t) := good_skip (good_skip hg)
    have hgbt : Good (b :: t) := good_skip (good_tail hg)
    have hgabt : Good (a :: b :: t) :=
      good_tail (hg.of_perm ((List.Perm.swap c b t).cons a |>.trans (List.Perm.swap c a _)))
    have hkey' : ∀ u ∈ a :: b :: t, ∀ v ∈ a :: b :: t, key u = key v → u = v := by
      intro u hu v hv
      apply hkey <;> simp at hu hv ⊢ <;> tauto
    have lk : ∀ p q j y, S.len (S.swap p q j y) = S.len y := S.len_swap
    by_cases ha : key c < key a <;> by_cases hb : key c < key b
    · have hy : k + 1 + 1 + 1 + t.length ≤ S.len (S.swap a c (k + 1) (S.swap a b k x)) := by
        simp only [lk]; omega
      have hz : k + 1 + 1 + 1 + t.length ≤ S.len (S.swap b c (k + 1) x) := by
        simp only [lk]; omega
      have e1 := S.ins_swap key hbc (show k + 2 ≤ k + 1 + 1 from le_rfl) hgat
        (by omega)
        (x := S.swap a c (k + 1) (S.swap a b k x))
      have e2 := S.ins_swap key hac (show k + 2 ≤ k + 1 + 1 from le_rfl) hgbt (by omega)
        (x := S.swap b c (k + 1) x)
      rw [S.swap_braid hab hac hbc (by omega)] at e1
      obtain ⟨e1a, e1b⟩ := Prod.ext_iff.1 e1
      obtain ⟨e2a, e2b⟩ := Prod.ext_iff.1 e2
      simp only at e1a e1b e2a e2b
      simp only [S.ins_cons_pos key ha, S.ins_cons_pos key hb]
      rw [← e1b, ← e2b, ← e1a, ← e2a]
      have hi := ins_ins (k := k + 1) (x := S.swap a c k (S.swap b c (k + 1) x)) hgabt
        (by simp only [lk]; omega) hkey'
      exact congrArg (fun r : Raw E => (c :: r.1, r.2)) hi
    · have hba : key b < key a := by omega
      simp only [S.ins_cons_pos key ha, S.ins_cons_neg key hb, S.ins_cons_pos key hba]
    · have hab' : key a < key b := by omega
      simp only [S.ins_cons_neg key ha, S.ins_cons_pos key hb, S.ins_cons_pos key hab']
      rw [S.swap_swap hab (by omega)]
    · simp only [S.ins_cons_neg key ha, S.ins_cons_neg key hb]
      rcases lt_or_gt_of_ne hne with h | h
      · simp only [S.ins_cons_pos key h, S.ins_cons_neg key (show ¬ _ from Nat.lt_asymm h),
          S.ins_cons_neg key hb]
        rw [S.swap_swap hab (by omega)]
      · simp only [S.ins_cons_pos key h, S.ins_cons_neg key (show ¬ _ from Nat.lt_asymm h),
          S.ins_cons_neg key ha]

/-- Keys tell apart the chords of a layout. -/
def KeyOn (key : Chord → ℕ) (l : List Chord) : Prop :=
  ∀ u ∈ l, ∀ v ∈ l, key u = key v → u = v

/-- Sorting forgets an exchange. -/
theorem sort_exchange : ∀ (k : ℕ) (pre : List Chord) {a b : Chord} {post : List Chord} {x : E},
    Good (pre ++ a :: b :: post) → k + (pre ++ a :: b :: post).length ≤ S.len x →
    KeyOn key (pre ++ a :: b :: post) →
    S.sort key k (pre ++ b :: a :: post) (S.swap a b (k + pre.length) x) =
      S.sort key k (pre ++ a :: b :: post) x
  | k, [], a, b, post, x => fun hg hlen hkey => by
    simp only [List.nil_append, List.length_nil, Nat.add_zero, List.length_cons] at *
    simp only [sort]
    rw [S.sort_swap key (good_head hg) le_rfl (good_tail (good_tail hg)) (by omega)]
    have hp := S.sort_perm key (k + 2) post x
    refine S.ins_ins key (hg.of_perm ((hp.symm.cons b).cons a))
      (by rw [S.sort_len, hp.length_eq]; omega) fun u hu v hv => ?_
    apply hkey <;> simp [hp.mem_iff] at hu hv ⊢ <;> assumption
  | k, c :: pre, a, b, post, x => fun hg hlen hkey => by
    simp only [List.cons_append, List.length_cons] at *
    simp only [sort]
    have e := sort_exchange (k + 1) pre (a := a) (b := b) (post := post) (x := x) (good_tail hg)
      (by omega) (fun u hu v hv => hkey u (List.mem_cons_of_mem c hu) v (List.mem_cons_of_mem c hv))
    rw [show k + (pre.length + 1) = k + 1 + pre.length by omega, e]

/-- An insertion keeps the keys increasing. -/
theorem ins_sorted : ∀ (k : ℕ) (a : Chord) (t : List Chord) (x : E),
    t.Pairwise (fun u v => key u ≤ key v) →
    (S.ins key k a t x).1.Pairwise (fun u v => key u ≤ key v)
  | _, a, [], _ => fun _ => List.pairwise_singleton _ a
  | k, a, b :: t, x => fun ht => by
    obtain ⟨hb, ht'⟩ := List.pairwise_cons.1 ht
    by_cases h : key b < key a
    · rw [S.ins_cons_pos key h]
      refine List.pairwise_cons.2 ⟨fun v hv => ?_, ins_sorted (k + 1) a t _ ht'⟩
      rcases List.mem_cons.1 ((S.ins_perm key (k + 1) a t _).mem_iff.1 hv) with rfl | hv
      · exact Nat.le_of_lt h
      · exact hb v hv
    · rw [S.ins_cons_neg key h]
      refine List.pairwise_cons.2 ⟨fun v hv => ?_, ht⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact Nat.le_of_not_lt h
      · exact Nat.le_trans (Nat.le_of_not_lt h) (hb v hv)

/-- Sorting puts the keys in increasing order. -/
theorem sort_sorted : ∀ (k : ℕ) (l : List Chord) (x : E),
    (S.sort key k l x).1.Pairwise (fun u v => key u ≤ key v)
  | _, [], _ => List.Pairwise.nil
  | k, a :: t, x => S.ins_sorted key k a _ _ (sort_sorted (k + 1) t x)

/-- A sequence of exchanges, each of a pair that `P` allows. -/
inductive Moves (P : Chord → Chord → Prop) : Raw E → Raw E → Prop
  | refl (s : Raw E) : Moves P s s
  | step (pre : List Chord) (a b : Chord) (post : List Chord) (x : E) {t : Raw E} :
      P a b → Moves P (pre ++ b :: a :: post, S.swap a b pre.length x) t →
        Moves P (pre ++ a :: b :: post, x) t

/-- Sequences of exchanges compose. -/
theorem Moves.trans {P : Chord → Chord → Prop} {s t r : Raw E} (h : S.Moves P s t)
    (h' : S.Moves P t r) : S.Moves P s r := by
  induction h with
  | refl => exact h'
  | step pre a b post x hp _ ih => exact .step pre a b post x hp (ih h')

/-- The chord `u` is out of order above `v`. -/
def Inverted (key : Chord → ℕ) (u v : Chord) : Prop := key v < key u

/-- An insertion exchanges only pairs out of order. -/
theorem moves_ins : ∀ (pre : List Chord) (a : Chord) (t : List Chord) (x : E),
    S.Moves (Inverted key) (pre ++ a :: t, x)
      (pre ++ (S.ins key pre.length a t x).1, (S.ins key pre.length a t x).2)
  | pre, a, [], x => .refl _
  | pre, a, c :: t, x => by
    by_cases h : key c < key a
    · rw [S.ins_cons_pos key h]
      refine .step pre a c t x h ?_
      have := moves_ins (pre ++ [c]) a t (S.swap a c pre.length x)
      simpa using this
    · rw [S.ins_cons_neg key h]
      exact .refl _

/-- Sorting exchanges only pairs out of order. -/
theorem moves_sort : ∀ (pre l : List Chord) (x : E),
    S.Moves (Inverted key) (pre ++ l, x)
      (pre ++ (S.sort key pre.length l x).1, (S.sort key pre.length l x).2)
  | pre, [], x => .refl _
  | pre, a :: t, x => by
    have h := moves_sort (pre ++ [a]) t x
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton] at h
    exact Moves.trans S h (S.moves_ins key pre a _ _)

end SwapData

end HandleCalculus.FreeBP
