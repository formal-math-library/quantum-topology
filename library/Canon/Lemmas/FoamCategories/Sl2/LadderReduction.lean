/-
A closed ladder with labels at most two reduces to the empty ladder by exchanges and circle moves.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction of closed ladders with labels at most two

A ladder is a word of rungs `(i, raise, r)`, the rightmost first: the rung moves `r` from the
upright `i + 1` to the upright `i` if it raises, back otherwise.  Its labels stay in `[0, 2]`.
Between decreasing sequences of zeros and twos every such ladder becomes empty by moves at a
raising rung applied straight after a lowering one: an exchange, the removal of the pair, its
replacement by one thin rung, or the removal of a circle.  Only the last changes the number of
colourings, so an invariant of closed webs is determined by its behaviour under these moves.

## Main results

* `FoamCat.Sl2.PlainRung.closed_induction`: induction over closed ladders.
-/

namespace FoamCat.Sl2.PlainRung

/-- A rung: its left upright, whether it raises, and how much it moves. -/
abbrev _root_.FoamCat.Sl2.PlainRung := ℕ × Bool × ℕ

/-- The change of the label of the upright `k` by a rung. -/
def delta : PlainRung → ℕ → ℤ
  | (i, b, r), k =>
    (if b = true then (r : ℤ) else -r) * ((if k = i then 1 else 0) - if k = i + 1 then 1 else 0)

/-- The labels on the left of a word, from those on its right. -/
def labelsAfter : List PlainRung → (ℕ → ℤ) → ℕ → ℤ
  | [], ℓ => ℓ
  | x :: w, ℓ => fun k => labelsAfter w ℓ k + delta x k

/-- All rungs move something and all labels lie in `[0, 2]`. -/
def Valid : List PlainRung → (ℕ → ℤ) → Prop
  | [], ℓ => ∀ k, 0 ≤ ℓ k ∧ ℓ k ≤ 2
  | x :: w, ℓ => 0 < x.2.2 ∧ Valid w ℓ ∧
      ∀ k, 0 ≤ labelsAfter (x :: w) ℓ k ∧ labelsAfter (x :: w) ℓ k ≤ 2

/-- The total amount moved. -/
def thickness (w : List PlainRung) : ℕ :=
  (w.map fun x => x.2.2).sum

/-- The labels after a concatenation. -/
theorem labelsAfter_append (u v : List PlainRung) (ℓ : ℕ → ℤ) :
    labelsAfter (u ++ v) ℓ = labelsAfter u (labelsAfter v ℓ) := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [labelsAfter, ih]

/-- The labels on the left of a valid word lie in `[0, 2]`. -/
theorem Valid.range {w : List PlainRung} {ℓ : ℕ → ℤ} (h : Valid w ℓ) :
    ∀ k, 0 ≤ labelsAfter w ℓ k ∧ labelsAfter w ℓ k ≤ 2 := by
  cases w with
  | nil => exact h
  | cons x w => exact h.2.2

/-- Every rung of a valid word moves something. -/
theorem Valid.pos_of_mem {w : List PlainRung} {ℓ : ℕ → ℤ} (h : Valid w ℓ) {x : PlainRung} (hx : x ∈ w) :
    0 < x.2.2 := by
  induction w with
  | nil => simp at hx
  | cons y w ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact ih h.2.1 hx

/-- A concatenation is valid when both parts are. -/
theorem valid_append {u v : List PlainRung} {ℓ : ℕ → ℤ} :
    Valid (u ++ v) ℓ ↔ Valid v ℓ ∧ Valid u (labelsAfter v ℓ) := by
  induction u with
  | nil => exact ⟨fun h => ⟨h, h.range⟩, fun h => h.1⟩
  | cons x u ih => simp [Valid, ih, labelsAfter, labelsAfter_append, and_assoc, and_left_comm]

/-- A part of a valid word may be replaced by a valid one with the same effect on the labels. -/
theorem Valid.replace {p m m' q : List PlainRung} {ℓ : ℕ → ℤ} (h : Valid (p ++ m ++ q) ℓ)
    (hm : Valid m' (labelsAfter q ℓ))
    (he : labelsAfter m' (labelsAfter q ℓ) = labelsAfter m (labelsAfter q ℓ)) :
    Valid (p ++ m' ++ q) ℓ ∧ labelsAfter (p ++ m' ++ q) ℓ = labelsAfter (p ++ m ++ q) ℓ := by
  rw [List.append_assoc, valid_append, valid_append, labelsAfter_append] at h
  refine ⟨?_, by simp only [labelsAfter_append, he]⟩
  rw [List.append_assoc, valid_append, valid_append, labelsAfter_append]
  exact ⟨⟨h.1.1, hm⟩, he ▸ h.2⟩

/-- A nonempty word of lowering rungs lowers some label. -/
theorem exists_labelsAfter_lt {w : List PlainRung} {ℓ : ℕ → ℤ} (hw : ∀ x ∈ w, x.2.1 = false)
    (hpos : ∀ x ∈ w, 0 < x.2.2) (hne : w ≠ []) : ∃ k, labelsAfter w ℓ k < ℓ k := by
  have hex : ∃ k, ∃ x ∈ w, x.1 = k := ⟨_, _, List.head_mem hne, rfl⟩
  refine ⟨Nat.find hex, ?_⟩
  obtain ⟨x₀, hx₀, hk⟩ := Nat.find_spec hex
  have key : ∀ v : List PlainRung, (∀ x ∈ v, x ∈ w) →
      labelsAfter v ℓ (Nat.find hex) ≤ ℓ (Nat.find hex) ∧
        ((∃ x ∈ v, x.1 = Nat.find hex) → labelsAfter v ℓ (Nat.find hex) < ℓ (Nat.find hex)) := by
    intro v
    induction v with
    | nil => exact fun _ => ⟨le_rfl, fun h => by simp at h⟩
    | cons x v ih =>
      intro hv
      obtain ⟨h1, h2⟩ := ih fun y hy => hv y (List.mem_cons_of_mem _ hy)
      obtain ⟨i, b, r⟩ := x
      have hx := hv _ (List.mem_cons_self ..)
      obtain rfl : b = false := hw _ hx
      have hr : 0 < r := hpos _ hx
      have hi : Nat.find hex ≤ i := Nat.find_min' hex ⟨_, hx, rfl⟩
      simp only [labelsAfter, delta, Bool.false_eq_true, if_false]
      rw [if_neg (show Nat.find hex ≠ i + 1 by omega)]
      by_cases he : Nat.find hex = i
      · rw [if_pos he]
        refine ⟨?_, fun _ => ?_⟩ <;> linarith [(Int.natCast_pos.2 hr : (0 : ℤ) < r)]
      · rw [if_neg he]
        refine ⟨by linarith, ?_⟩
        rintro ⟨y, hy, hyk⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact absurd hyk.symm he
        · linarith [h2 ⟨y, hy, hyk⟩]
  exact (key w fun _ => id).2 ⟨x₀, hx₀, hk⟩

/-- A word of lowering rungs alone, or a last raising rung followed by lowering ones. -/
theorem all_false_or_exists_last_true (w : List PlainRung) :
    (∀ x ∈ w, x.2.1 = false) ∨
      ∃ p i r q, (∀ x ∈ q, x.2.1 = false) ∧ w = p ++ (i, true, r) :: q := by
  induction w with
  | nil => exact Or.inl (by simp)
  | cons x w ih =>
    rcases ih with h | ⟨p, i, r, q, hq, rfl⟩
    · obtain ⟨i, b, r⟩ := x
      cases b
      · exact Or.inl (by simpa using h)
      · exact Or.inr ⟨[], i, r, w, h, rfl⟩
    · exact Or.inr ⟨x :: p, i, r, q, hq, rfl⟩

/-- The moves: each replaces a raising rung applied straight after a lowering one, given the
labels before the two; the last component says whether a circle is removed. -/
inductive Move : (ℕ → ℤ) → List PlainRung → List PlainRung → Bool → Prop
  | exchange (ν i j r s) (h : i ≠ j) :
      Move ν [(i, true, r), (j, false, s)] [(j, false, s), (i, true, r)] false
  | swap (ν i) (h : ν i = 1) (h' : ν (i + 1) = 1) :
      Move ν [(i, true, 1), (i, false, 1)] [(i, false, 1), (i, true, 1)] false
  | cancel (ν i) (h : ν i = ν (i + 1) + 1) :
      Move ν [(i, true, 1), (i, false, 1)] [] false
  | cancelThick (ν i) (h : ν i = 2) (h' : ν (i + 1) = 0) :
      Move ν [(i, true, 2), (i, false, 2)] [] false
  | lowerThin (ν i) (h : ν i = 2) (h' : ν (i + 1) = 0) :
      Move ν [(i, true, 1), (i, false, 2)] [(i, false, 1)] false
  | raiseThin (ν i) (h : ν i = 1) (h' : ν (i + 1) = 1) :
      Move ν [(i, true, 2), (i, false, 1)] [(i, true, 1)] false
  | circle (ν i) (h : ν i = 2) (h' : ν (i + 1) = 0) :
      Move ν [(i, true, 1), (i, false, 1)] [] true

/-- A move keeps the labels at the two ends. -/
theorem Move.labelsAfter_eq {ν : ℕ → ℤ} {m m' : List PlainRung} {b : Bool} (h : Move ν m m' b) :
    labelsAfter m' ν = labelsAfter m ν := by
  funext k
  cases h <;> simp only [labelsAfter, delta, Bool.false_eq_true, if_false, if_true] <;>
    push_cast <;> ring

/-- A move of a valid word gives a valid word. -/
theorem Move.valid {ν : ℕ → ℤ} {m m' : List PlainRung} {b : Bool} (h : Move ν m m' b)
    (hm : Valid m ν) : Valid m' ν := by
  cases h with
  | exchange i j r s hij =>
    obtain ⟨hr, ⟨hs, hν, hF⟩, hE⟩ := hm
    refine ⟨hs, ⟨hr, hν, fun k => ?_⟩, fun k => ?_⟩ <;>
      (have h0 := hν k; have h1 := hF k; have h2 := hE k
       simp only [labelsAfter, delta, Bool.false_eq_true, if_false, if_true, mul_sub, mul_ite,
         mul_one, mul_zero] at hs hr h1 h2 ⊢
       split_ifs at h1 h2 ⊢ <;> constructor <;> omega)
  | swap i h1 h2 =>
    obtain ⟨-, ⟨-, hν, -⟩, -⟩ := hm
    refine ⟨Nat.one_pos, ⟨Nat.one_pos, hν, fun k => ?_⟩, fun k => ?_⟩ <;>
      (have := hν k
       simp only [labelsAfter, delta, Bool.false_eq_true, if_false, if_true, mul_sub, mul_ite,
         mul_one, mul_zero, Nat.cast_one]
       split_ifs <;> subst_vars <;> constructor <;> omega)
  | cancel i _ => exact hm.2.1.2.1
  | cancelThick i _ _ => exact hm.2.1.2.1
  | circle i _ _ => exact hm.2.1.2.1
  | lowerThin i h1 h2 =>
    obtain ⟨-, ⟨-, hν, -⟩, -⟩ := hm
    refine ⟨Nat.one_pos, hν, fun k => ?_⟩
    have := hν k
    simp only [labelsAfter, delta, Bool.false_eq_true, if_false, mul_sub, mul_ite, mul_one,
      mul_zero, Nat.cast_one]
    split_ifs <;> subst_vars <;> constructor <;> omega
  | raiseThin i h1 h2 =>
    obtain ⟨-, ⟨-, hν, -⟩, -⟩ := hm
    refine ⟨Nat.one_pos, hν, fun k => ?_⟩
    have := hν k
    simp only [labelsAfter, delta, if_true, mul_sub, mul_ite, mul_one, mul_zero, Nat.cast_one]
    split_ifs <;> subst_vars <;> constructor <;> omega

/-- A valid raising rung straight after a lowering one admits a move. -/
theorem exists_move {ν : ℕ → ℤ} {i j r s : ℕ} (hm : Valid [(i, true, r), (j, false, s)] ν) :
    ∃ m' b, Move ν [(i, true, r), (j, false, s)] m' b ∧
      (m' = [(j, false, s), (i, true, r)] ∨ thickness m' < r + s) := by
  by_cases hij : i = j
  · subst hij
    obtain ⟨hr, ⟨hs, hν, hF⟩, hE⟩ := hm
    have a := hν i
    have b := hν (i + 1)
    have c := hF i
    have d := hF (i + 1)
    have e := hE i
    have f := hE (i + 1)
    simp only [labelsAfter, delta, Bool.false_eq_true, if_false, if_true] at c d e f
    simp at hr hs c d e f
    obtain rfl | rfl : r = 1 ∨ r = 2 := by omega
    · obtain rfl | rfl : s = 1 ∨ s = 2 := by omega
      · by_cases h1 : ν i = ν (i + 1) + 1
        · exact ⟨_, _, .cancel ν i h1, Or.inr (by simp [thickness])⟩
        · by_cases h2 : ν i = 2
          · exact ⟨_, _, .circle ν i h2 (by omega), Or.inr (by simp [thickness])⟩
          · exact ⟨_, _, .swap ν i (by omega) (by omega), Or.inl rfl⟩
      · exact ⟨_, _, .lowerThin ν i (by omega) (by omega), Or.inr (by simp [thickness])⟩
    · obtain rfl | rfl : s = 1 ∨ s = 2 := by omega
      · exact ⟨_, _, .raiseThin ν i (by omega) (by omega), Or.inr (by simp [thickness])⟩
      · exact ⟨_, _, .cancelThick ν i (by omega) (by omega), Or.inr (by simp [thickness])⟩
  · exact ⟨_, _, .exchange ν i j r s hij, Or.inl rfl⟩

/-- **Induction over closed ladders.** At a decreasing sequence of zeros and twos, a property of
closed ladders that holds for the empty one and passes back along every move holds for all. -/
theorem closed_induction {ℓ : ℕ → ℤ} (h02 : ∀ k, ℓ k = 0 ∨ ℓ k = 2)
    (hanti : ∀ k, ℓ (k + 1) ≤ ℓ k) {P : List PlainRung → Prop} (hnil : P [])
    (hmove : ∀ p m m' q b, Move (labelsAfter q ℓ) m m' b → Valid (p ++ m ++ q) ℓ →
      labelsAfter (p ++ m ++ q) ℓ = ℓ → P (p ++ m' ++ q) → P (p ++ m ++ q))
    (w : List PlainRung) (hv : Valid w ℓ) (hclosed : labelsAfter w ℓ = ℓ) : P w := by
  suffices H : ∀ n m p i r q, (∀ x ∈ q, x.2.1 = false) → Valid (p ++ (i, true, r) :: q) ℓ →
      labelsAfter (p ++ (i, true, r) :: q) ℓ = ℓ → thickness (p ++ (i, true, r) :: q) = n →
        q.length = m → P (p ++ (i, true, r) :: q) by
    rcases all_false_or_exists_last_true w with hF | ⟨p, i, r, q, hq, rfl⟩
    · by_cases h0 : w = []
      · exact h0 ▸ hnil
      · obtain ⟨k, hk⟩ := exists_labelsAfter_lt (ℓ := ℓ) hF (fun _ => hv.pos_of_mem) h0
        rw [hclosed] at hk
        exact absurd hk (lt_irrefl _)
    · exact H _ _ p i r q hq hv hclosed rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro m
    induction m with
    | zero =>
      intro p i r q _ hv _ _ hm
      obtain rfl : q = [] := List.length_eq_zero_iff.1 hm
      obtain ⟨hr, -, hE⟩ := (valid_append.1 hv).1
      have h1 := (hE i).2
      have h2 := (hE (i + 1)).1
      simp only [labelsAfter, delta, if_true] at h1 h2
      simp at hr h1 h2
      have := hanti i
      rcases h02 i with e | e <;> rcases h02 (i + 1) with e' | e' <;> omega
    | succ m ihm =>
      intro p i r q hq hv hc hn hm
      obtain ⟨⟨j, t, s⟩, q, rfl⟩ := List.exists_cons_of_length_eq_add_one hm
      obtain rfl : t = false := hq _ (List.mem_cons_self ..)
      have hq' : ∀ x ∈ q, x.2.1 = false := fun x hx => hq x (List.mem_cons_of_mem _ hx)
      have he : p ++ (i, true, r) :: (j, false, s) :: q =
          p ++ [(i, true, r), (j, false, s)] ++ q := by simp
      rw [he] at hv hc hn ⊢
      have hmid : Valid [(i, true, r), (j, false, s)] (labelsAfter q ℓ) := by
        rw [List.append_assoc, valid_append, valid_append] at hv
        exact hv.1.2
      obtain ⟨m', b, hmove', hsize⟩ := exists_move hmid
      obtain ⟨hv', hl'⟩ := hv.replace (hmove'.valid hmid) hmove'.labelsAfter_eq
      rw [hc] at hl'
      refine hmove p _ m' q b hmove' hv hc ?_
      rcases hsize with rfl | hsize
      · have e' : p ++ [(j, false, s), (i, true, r)] ++ q =
            (p ++ [(j, false, s)]) ++ (i, true, r) :: q := by simp
        rw [e'] at hv' hl' ⊢
        refine ihm _ i r q hq' hv' hl' ?_ (by simpa using hm)
        rw [← hn]
        simp [thickness]
        omega
      · rcases all_false_or_exists_last_true (p ++ m' ++ q) with hF | ⟨p', i', r', q', hr, e'⟩
        · by_cases h0 : p ++ m' ++ q = []
          · exact h0 ▸ hnil
          · obtain ⟨k, hk⟩ :=
              exists_labelsAfter_lt (ℓ := ℓ) hF (fun _ => hv'.pos_of_mem) h0
            rw [hl'] at hk
            exact absurd hk (lt_irrefl _)
        · rw [e'] at hv' hl' ⊢
          refine ihn _ ?_ _ p' i' r' q' hr hv' hl' rfl rfl
          rw [← e', ← hn]
          simp [thickness] at hsize ⊢
          omega

end FoamCat.Sl2.PlainRung
