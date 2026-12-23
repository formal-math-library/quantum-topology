/-
Column words and the induction that reduces them to the empty word.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Induction
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.SplitIfs

/-!
# Column words

A state of the columns of the brick grid is a height for every column whose steps from a column to
the next lie between `0` and `N`, the thickness of the upward strand between them. An operation
changes the height of one column. A closed word is a word of operations through states which
returns to the state it starts from.

A property of closed words that holds for the empty word and passes through the three relations
slide (changes of different columns commute), switch (the commutator of raising and lowering one
column) and merge (two consecutive changes of one column in the same direction) holds for all
closed words, if the start is a state in which no column can be lowered: the first lowering moves
down to the start, where it is invalid, and a word that only raises and returns is empty.

* `GlFoam.ColumnWord.IsState`, `GlFoam.ColumnWord.IsWord`, `GlFoam.ColumnWord.IsClosedWord`
* `GlFoam.ColumnWord.induction`: the induction.
-/

namespace GlFoam.ColumnWord

/-- The heights of the columns step down by at least `0` and at most `N` from each to the next. -/
def IsState (N : ℕ) (h : ℤ → ℤ) : Prop :=
  ∀ k, 0 ≤ h k - h (k + 1) ∧ h k - h (k + 1) ≤ N

/-- The state after the change `op.2` of the column `op.1`. -/
def step (h : ℤ → ℤ) (op : ℤ × ℤ) : ℤ → ℤ :=
  h + Pi.single op.1 op.2

/-- The state after all changes of a word. -/
def endState (h : ℤ → ℤ) (w : List (ℤ × ℤ)) : ℤ → ℤ :=
  w.foldl step h

/-- Every change of the word leads to a state. -/
def IsWord (N : ℕ) : (ℤ → ℤ) → List (ℤ × ℤ) → Prop
  | _, [] => True
  | h, op :: w => IsState N (step h op) ∧ IsWord N (step h op) w

/-- The word runs through states and ends where it starts. -/
def IsClosedWord (N : ℕ) (h : ℤ → ℤ) (w : List (ℤ × ℤ)) : Prop :=
  IsWord N h w ∧ endState h w = h

variable {N : ℕ} {h : ℤ → ℤ} {u v w : List (ℤ × ℤ)}

/-- A concatenation is a word exactly when its parts are, the second from where the first ends. -/
theorem isWord_append :
    IsWord N h (u ++ v) ↔ IsWord N h u ∧ IsWord N (endState h u) v := by
  induction u generalizing h with
  | nil => simp [IsWord, endState]
  | cons op u ih =>
    simp only [List.cons_append, IsWord, ih, and_assoc]
    rfl

/-- The end state of a concatenation is reached by running one part after the other. -/
theorem endState_append : endState h (u ++ v) = endState (endState h u) v :=
  List.foldl_append ..

/-- The end state of a word starts from the state after its first operation. -/
theorem endState_cons (op : ℤ × ℤ) : endState h (op :: v) = endState (step h op) v :=
  rfl

/-- The state at the end of a word of states, started at a state, is a state. -/
theorem IsWord.isState_endState (hw : IsWord N h w) (hh : IsState N h) :
    IsState N (endState h w) := by
  induction w generalizing h with
  | nil => exact hh
  | cons op w ih => exact ih hw.2 hw.1

/-- Raising a column and then lowering another may be done in the other order. -/
theorem isState_step_neg_of_ne {c d : ℤ} (hcd : c ≠ d) (h0 : IsState N h)
    (h1 : IsState N (step h (c, 1))) (h2 : IsState N (step (step h (c, 1)) (d, -1))) :
    IsState N (step h (d, -1)) := by
  intro k
  have a := h0 k
  have b := h1 k
  have e := h2 k
  simp only [step, Pi.add_apply, Pi.single_apply] at b e ⊢
  split_ifs at b e ⊢ <;> omega

/-- Two operations on a state commute. -/
theorem step_comm (op op' : ℤ × ℤ) : step (step h op) op' = step (step h op') op := by
  simp only [step, add_assoc, add_comm (Pi.single (M := fun _ : ℤ => ℤ) op.1 op.2)]

/-- Between a state and a state differing in one column lie only states. -/
theorem isState_step_of_between {c m m' : ℤ} (h0 : IsState N h)
    (h1 : IsState N (step h (c, m')))
    (hm : 0 ≤ m ∧ m ≤ m' ∨ m' ≤ m ∧ m ≤ 0) : IsState N (step h (c, m)) := by
  intro k
  have a := h0 k
  have b := h1 k
  simp only [step, Pi.add_apply, Pi.single_apply] at b ⊢
  split_ifs at b ⊢ <;> omega

/-- Two changes of one column add up. -/
theorem step_step_same (c m m' : ℤ) : step (step h (c, m)) (c, m') = step h (c, m + m') := by
  simp only [step, Pi.single_add, add_assoc]

/-- A change by zero changes nothing. -/
theorem step_zero (c : ℤ) : step h (c, 0) = h := by simp [step]

/-- A column changed by a word of raisings has risen as often as the word names it. -/
theorem endState_apply_of_forall_eq_one (hw : ∀ op ∈ w, op.2 = (1 : ℤ)) (k : ℤ) :
    endState h w k = h k + (w.map Prod.fst).count k := by
  induction w generalizing h with
  | nil => simp [endState]
  | cons op w ih =>
    rw [endState_cons, ih fun o ho => hw o (List.mem_cons_of_mem _ ho)]
    have h1 := hw op (List.mem_cons_self ..)
    by_cases hk : op.1 = k
    · subst hk
      simp [step, h1]
      omega
    · simp [step, h1, hk, Ne.symm hk]

/-- A word of raisings that returns to its start is empty. -/
theorem eq_nil_of_forall_eq_one (hw : ∀ op ∈ w, op.2 = (1 : ℤ)) (hend : endState h w = h) :
    w = [] := by
  match w with
  | [] => rfl
  | op :: w =>
    have := endState_apply_of_forall_eq_one hw op.1 (h := h)
    rw [hend] at this
    simp only [List.map_cons, List.count_cons_self] at this
    omega

/-- The word with the lowering moved one place down is closed, if the raising and the lowering
change different columns. -/
theorem IsClosedWord.swap {c d : ℤ} (hh : IsState N h) (hcd : c ≠ d)
    (hw : IsClosedWord N h (u ++ (c, 1) :: (d, -1) :: v)) :
    IsClosedWord N h (u ++ (d, -1) :: (c, 1) :: v) := by
  obtain ⟨hw, hend⟩ := hw
  rw [isWord_append] at hw
  obtain ⟨hu, h1, h2, hv⟩ := hw
  refine ⟨isWord_append.2 ⟨hu, isState_step_neg_of_ne hcd (hu.isState_endState hh) h1 h2, ?_, ?_⟩,
    ?_⟩
  · rwa [step_comm]
  · rwa [step_comm]
  · rw [endState_append, endState_cons, endState_cons] at hend ⊢
    rwa [step_comm]

/-- Raising and lowering one column may be removed. -/
theorem IsClosedWord.erase {c : ℤ} (hw : IsClosedWord N h (u ++ (c, 1) :: (c, -1) :: v)) :
    IsClosedWord N h (u ++ v) := by
  obtain ⟨hw, hend⟩ := hw
  rw [isWord_append] at hw
  obtain ⟨hu, -, -, hv⟩ := hw
  rw [step_step_same, add_neg_cancel, step_zero] at hv
  rw [endState_append, endState_cons, endState_cons, step_step_same, add_neg_cancel,
    step_zero] at hend
  exact ⟨isWord_append.2 ⟨hu, hv⟩, by rwa [endState_append]⟩

/-- A change of one column may be split into two in the same direction. -/
theorem IsClosedWord.split {c m m' : ℤ} (hh : IsState N h) (hm : 0 ≤ m ∧ 0 ≤ m' ∨ m ≤ 0 ∧ m' ≤ 0)
    (hw : IsClosedWord N h (u ++ (c, m + m') :: v)) :
    IsClosedWord N h (u ++ (c, m) :: (c, m') :: v) := by
  obtain ⟨hw, hend⟩ := hw
  rw [isWord_append] at hw
  obtain ⟨hu, h1, hv⟩ := hw
  refine ⟨isWord_append.2 ⟨hu, isState_step_of_between (hu.isState_endState hh) h1 (by omega),
    ?_, ?_⟩, ?_⟩
  · rwa [step_step_same]
  · rwa [step_step_same]
  · rw [endState_append, endState_cons, endState_cons, step_step_same]
    rwa [endState_append, endState_cons] at hend

variable {P : List (ℤ × ℤ) → Prop}

/-- The induction for words of unit changes: bring the first lowering down to the start. -/
theorem induction_unit (hh : IsState N h) (hlow : ∀ c, ¬ IsState N (step h (c, -1)))
    (hnil : P [])
    (hslide : ∀ u c d v, c ≠ d → IsClosedWord N h (u ++ (c, 1) :: (d, -1) :: v) →
      IsClosedWord N h (u ++ (d, -1) :: (c, 1) :: v) →
      P (u ++ (d, -1) :: (c, 1) :: v) → P (u ++ (c, 1) :: (d, -1) :: v))
    (hswitch : ∀ u c v, IsClosedWord N h (u ++ (c, 1) :: (c, -1) :: v) →
      (IsClosedWord N h (u ++ (c, -1) :: (c, 1) :: v) → P (u ++ (c, -1) :: (c, 1) :: v)) →
      P (u ++ v) → P (u ++ (c, 1) :: (c, -1) :: v))
    (hw : IsClosedWord N h w) (hunit : ∀ op ∈ w, op.2 = (1 : ℤ) ∨ op.2 = -1) : P w := by
  generalize hn : w.length = n
  induction n using Nat.strong_induction_on generalizing w with
  | _ n ihn => ?_
  suffices key : ∀ (u : List (ℤ × ℤ)) d v, (∀ op ∈ u, op.2 = (1 : ℤ)) →
      IsClosedWord N h (u ++ (d, -1) :: v) → (u ++ (d, -1) :: v).length = n →
      (∀ op ∈ v, op.2 = (1 : ℤ) ∨ op.2 = -1) → P (u ++ (d, -1) :: v) by
    by_cases hex : ∃ op ∈ w, op.2 = (-1 : ℤ)
    · obtain ⟨op, hop, hop2⟩ := hex
      obtain ⟨d, u, v, hd, hu, rfl⟩ : ∃ d u v, d.2 = (-1 : ℤ) ∧ (∀ op ∈ u, op.2 = (1 : ℤ)) ∧
          w = u ++ d :: v := by
        clear hw ihn key hn
        induction w with
        | nil => simp at hop
        | cons o w ih =>
          rcases hunit o (List.mem_cons_self ..) with ho | ho
          · have hop' : op ∈ w := by
              rcases List.mem_cons.1 hop with rfl | hop'
              · omega
              · exact hop'
            obtain ⟨d, u, v, hd, hu, rfl⟩ :=
              ih (fun o ho => hunit o (List.mem_cons_of_mem _ ho)) hop'
            refine ⟨d, o :: u, v, hd, ?_, rfl⟩
            intro o' ho'
            rcases List.mem_cons.1 ho' with rfl | ho'
            exacts [ho, hu o' ho']
          · exact ⟨o, [], w, ho, by simp, rfl⟩
      obtain ⟨d, m⟩ := d
      obtain rfl : m = -1 := hd
      exact key u d v hu hw hn fun o ho => hunit o (by simp [ho])
    · have hw1 : ∀ op ∈ w, op.2 = (1 : ℤ) := fun o ho =>
        (hunit o ho).resolve_right fun h' => hex ⟨o, ho, h'⟩
      obtain rfl := eq_nil_of_forall_eq_one hw1 hw.2
      exact hnil
  intro u
  induction u using List.reverseRecOn with
  | nil => exact fun d v _ hc _ _ => absurd hc.1.1 (hlow d)
  | append_singleton u op ihu =>
    intro d v hu hc hl hv
    obtain ⟨c, m⟩ := op
    obtain rfl : m = 1 := hu (c, m) (by simp)
    have hu' : ∀ o ∈ u, o.2 = (1 : ℤ) := fun o ho => hu o (by simp [ho])
    have hv' : ∀ o ∈ (c, (1 : ℤ)) :: v, o.2 = (1 : ℤ) ∨ o.2 = -1 := by
      simpa using hv
    rw [List.append_assoc, List.singleton_append] at hc hl ⊢
    have hl' : (u ++ (d, -1) :: (c, 1) :: v).length = n := by
      simp only [List.length_append, List.length_cons] at hl ⊢
      omega
    by_cases hcd : c = d
    · subst hcd
      refine hswitch u c v hc (fun hs => ihu c _ hu' hs hl' hv') ?_
      refine ihn (u ++ v).length (by simp only [← hl, List.length_append, List.length_cons]; omega)
        hc.erase (fun o ho => ?_) rfl
      rcases List.mem_append.1 ho with ho | ho
      exacts [.inl (hu' o ho), hv o ho]
    · exact hslide u c d v hcd hc (hc.swap hh hcd) (ihu d _ hu' (hc.swap hh hcd) hl' hv')

/-- A property of closed words that holds for the empty word and passes through slide, switch and
merge holds for every closed word of non-zero changes, if no column can be lowered at the start. -/
theorem induction (hh : IsState N h) (hlow : ∀ c, ¬ IsState N (step h (c, -1)))
    (hnil : P [])
    (hslide : ∀ u c d v, c ≠ d → IsClosedWord N h (u ++ (c, 1) :: (d, -1) :: v) →
      IsClosedWord N h (u ++ (d, -1) :: (c, 1) :: v) →
      P (u ++ (d, -1) :: (c, 1) :: v) → P (u ++ (c, 1) :: (d, -1) :: v))
    (hswitch : ∀ u c v, IsClosedWord N h (u ++ (c, 1) :: (c, -1) :: v) →
      (IsClosedWord N h (u ++ (c, -1) :: (c, 1) :: v) → P (u ++ (c, -1) :: (c, 1) :: v)) →
      P (u ++ v) → P (u ++ (c, 1) :: (c, -1) :: v))
    (hmerge : ∀ u c m s v, (0 < m ∧ s = (1 : ℤ) ∨ m < 0 ∧ s = -1) →
      IsClosedWord N h (u ++ (c, m + s) :: v) → IsClosedWord N h (u ++ (c, m) :: (c, s) :: v) →
      P (u ++ (c, m) :: (c, s) :: v) → P (u ++ (c, m + s) :: v))
    (hw : IsClosedWord N h w) (hne : ∀ op ∈ w, op.2 ≠ (0 : ℤ)) : P w := by
  generalize hn : (w.map fun op => op.2.natAbs - 1).sum = n
  induction n using Nat.strong_induction_on generalizing w with
  | _ n ih => ?_
  by_cases hex : ∀ op ∈ w, op.2 = (1 : ℤ) ∨ op.2 = -1
  · exact induction_unit hh hlow hnil hslide hswitch hw hex
  simp only [not_forall, not_or] at hex
  obtain ⟨⟨c, M⟩, hmem, hM1, hM2⟩ := hex
  have hM0 := hne _ hmem
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hmem
  obtain ⟨m, s, hms, rfl⟩ : ∃ m s, (0 < m ∧ s = (1 : ℤ) ∨ m < 0 ∧ s = -1) ∧ M = m + s := by
    rcases lt_or_gt_of_ne hM0 with hneg | hpos
    · exact ⟨M + 1, -1, .inr ⟨by omega, rfl⟩, by omega⟩
    · exact ⟨M - 1, 1, .inl ⟨by omega, rfl⟩, by omega⟩
  have hc' := hw.split hh (m := m) (m' := s) (by omega)
  refine hmerge u c m s v hms hw hc' (ih _ ?_ hc' ?_ rfl)
  · simp only [← hn, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  · intro o ho
    simp only [List.mem_append, List.mem_cons] at ho
    rcases ho with ho | rfl | rfl | ho
    · exact hne o (by simp [ho])
    · simp only; omega
    · simp only; omega
    · exact hne o (by simp [ho])

end GlFoam.ColumnWord
