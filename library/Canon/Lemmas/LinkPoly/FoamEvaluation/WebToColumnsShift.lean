/-
Shifts of columns that make no event.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumns
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Shifts of columns

When no strand lies between the columns `b - 1` and `b`, the column `b` can take the height of the
column to its right: the gap hops right and the strand hops left, without an event.  A sweep of
such hops carries the gap past any number of columns.

## Main definitions

* `GlFoam.placed`: the heights of a regular level in consecutive columns.
* `GlFoam.shifted`: the heights after a sweep of hops.

## Main results

* `GlFoam.ColumnRun.exists_shift`: the sweep is a run without events.
* `GlFoam.ColumnRun.exists_insert`, `GlFoam.ColumnRun.exists_delete`: a gap moves from the left
  end of a level to inside it, and from inside it to the right end.
-/

namespace GlFoam

open Function

/-- The heights of a regular level in consecutive columns from `q` on, and zero elsewhere. -/
def placed (q : ℤ) (S : List ℤ) (c : ℤ) : ℤ :=
  if c < q then 0 else S.getD (c - q).toNat 0

/-- The heights with those of the `n` columns from `b` on replaced by the ones to their right,
raised by `g`. -/
def shifted (T : ℤ → ℤ) (b : ℤ) (n : ℕ) (g : ℤ) (c : ℤ) : ℤ :=
  if b ≤ c ∧ c < b + n then T (c + 1) + g else T c

/-- Columns left of a level carry zero. -/
theorem placed_of_lt {q c : ℤ} (S : List ℤ) (h : c < q) : placed q S c = 0 := if_pos h

/-- The first column of a level. -/
theorem placed_cons_self (q x : ℤ) (S : List ℤ) : placed q (x :: S) q = x := by
  simp [placed]

/-- The columns after the first one of a level. -/
theorem placed_cons_of_lt {q c : ℤ} (x : ℤ) (S : List ℤ) (h : q < c) :
    placed q (x :: S) c = placed (q + 1) S c := by
  have hn : (c - q).toNat = (c - (q + 1)).toNat + 1 := by omega
  rw [placed, placed, if_neg (by omega), if_neg (by omega), hn, List.getD_cons_succ]

/-- The columns of the first part of a level. -/
theorem placed_append_left {q c : ℤ} (A B : List ℤ) (h : c < q + A.length) :
    placed q (A ++ B) c = placed q A c := by
  unfold placed
  split_ifs with h'
  · rfl
  · exact List.getD_append _ _ _ _ (by omega)

/-- The columns from the second part of a level on. -/
theorem placed_append_right {q c : ℤ} (A B : List ℤ) (h : q + A.length ≤ c) :
    placed q (A ++ B) c = placed (q + A.length) B c := by
  unfold placed
  rw [if_neg (by omega), if_neg (by omega), List.getD_append_right _ _ _ _ (by omega)]
  congr 1
  omega

/-- A level moved by one column. -/
theorem placed_add_one (q : ℤ) (S : List ℤ) (c : ℤ) : placed (q + 1) S (c + 1) = placed q S c := by
  simp [placed]

/-- The column just after a first part is the next entry. -/
theorem placed_append_cons (q : ℤ) (A B : List ℤ) (x : ℤ) :
    placed q (A ++ x :: B) (q + A.length) = x := by
  rw [placed_append_right _ _ le_rfl, placed_cons_self]

/-- The last entry of a level is the last one in a column. -/
theorem placed_eq_zero_of_getLast? {q c : ℤ} {S : List ℤ} (hS : S.getLast? = some 0)
    (h : q + S.length ≤ c + 1) : placed q S c = 0 := by
  unfold placed
  split_ifs with h'
  · rfl
  · rw [List.getD_eq_getElem?_getD]
    rcases eq_or_lt_of_le (show S.length - 1 ≤ (c - q).toNat by omega) with h'' | h''
    · rw [← h'', ← List.getLast?_eq_getElem?, hS, Option.getD_some]
    · rw [List.getElem?_eq_none (by omega), Option.getD_none]

/-- A sweep over no columns changes nothing. -/
@[simp]
theorem shifted_zero (T : ℤ → ℤ) (b g : ℤ) : shifted T b 0 g = T := by
  funext c
  exact if_neg (by omega)

/-- A sweep over one column more ends with one hop. -/
theorem shifted_succ (T : ℤ → ℤ) (b : ℤ) (n : ℕ) (g : ℤ) :
    shifted T b (n + 1) g = update (shifted T b n g) (b + n) (T (b + n + 1) + g) := by
  funext c
  simp only [update_apply, shifted]
  split_ifs <;> first | rfl | omega | (subst c; rfl)

/-- Moving the gap in front of a level to inside it shifts the left part by one column. -/
theorem shifted_placed_insert {q L : ℤ} {A B : List ℤ} (h : (A ++ L :: B).head? = some 0) :
    shifted (placed q (A ++ L :: B)) q A.length 0 = placed (q - 1) (A ++ L :: L :: B) := by
  funext c
  simp only [shifted, add_zero]
  split_ifs with hc
  · have h1 := placed_add_one (q - 1) (A ++ L :: B) c
    rw [sub_add_cancel] at h1
    rw [h1, show A ++ L :: B = (A ++ [L]) ++ B by simp,
      show A ++ L :: L :: B = (A ++ [L]) ++ L :: B by simp,
      placed_append_left (A ++ [L]) B (by simp; omega),
      placed_append_left (A ++ [L]) (L :: B) (by simp; omega)]
  · rcases lt_or_ge c (q - 1) with h' | h'
    · rw [placed_of_lt _ (by omega), placed_of_lt _ h']
    rcases eq_or_lt_of_le h' with h'' | h''
    · subst h''
      rw [placed_of_lt _ (by omega)]
      cases A with
      | nil => simp only [List.nil_append, placed_cons_self]; simpa using h.symm
      | cons a A => simp only [List.cons_append, placed_cons_self]; simpa using h.symm
    · rw [placed_append_right _ _ (by omega), placed_append_right _ _ (by omega),
        placed_cons_of_lt L (L :: B) (by omega), show q - 1 + ↑A.length + 1 = q + ↑A.length by ring]

/-- Moving a gap inside a level to its right end shifts the right part by one column. -/
theorem shifted_placed_delete {q L : ℤ} {A B : List ℤ} (h : (L :: B).getLast? = some 0) :
    shifted (placed q (A ++ L :: L :: B)) (q + A.length + 1) B.length 0 =
      placed q (A ++ L :: B) := by
  funext c
  simp only [shifted, add_zero]
  rcases lt_or_ge c (q + A.length) with h' | h'
  · rw [if_neg (by omega), placed_append_left _ _ h', placed_append_left _ _ h']
  rw [placed_append_right _ (L :: B) h']
  split_ifs with hc
  · rw [placed_append_right _ _ (by omega), placed_cons_of_lt _ _ (by omega), placed_add_one]
  · rw [placed_append_right _ _ h']
    rcases eq_or_lt_of_le h' with h'' | h''
    · subst h''
      rw [placed_cons_self, placed_cons_self]
    · have h3 : (L :: L :: B).getLast? = some 0 := by
        rw [List.getLast?_cons_cons, h]
      rw [placed_eq_zero_of_getLast? h3 (by simp; omega),
        placed_eq_zero_of_getLast? h (by simp; omega)]

/-- The strands left of a place inside a level are those between the entries before it. -/
theorem strandsLeft_placed {q L : ℤ} {A B : List ℤ} (hh : (A ++ L :: B).head? = some 0)
    (hc : List.IsChain (· ≠ ·) (A ++ [L])) :
    strandsLeft (placed q (A ++ L :: B)) (q + A.length + 1) = A.length := by
  have key : {c : ℤ | c < q + A.length + 1 - 1 ∧
      placed q (A ++ L :: B) c ≠ placed q (A ++ L :: B) (c + 1)} =
      ↑(Finset.Ico q (q + A.length)) := by
    ext c
    simp only [add_sub_cancel_right, Set.mem_ofPred_eq, Finset.coe_Ico, Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨le_of_not_gt fun h3 => h2 ?_, h1⟩
      rw [placed_of_lt _ h3]
      rcases eq_or_lt_of_le (Int.add_one_le_iff.2 h3) with h4 | h4
      · rw [h4]
        cases A with
        | nil => rw [List.nil_append, placed_cons_self]; simpa using hh.symm
        | cons a A => rw [List.cons_append, placed_cons_self]; simpa using hh.symm
      · rw [placed_of_lt _ h4]
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, c = q + m := ⟨(c - q).toNat, by omega⟩
      have hm : m < A.length := by omega
      rw [show A ++ L :: B = (A ++ [L]) ++ B by simp,
        placed_append_left (A ++ [L]) B (by simp; omega),
        placed_append_left (c := q + m + 1) (A ++ [L]) B (by simp; omega)]
      unfold placed
      rw [if_neg (by omega), if_neg (by omega), show (q + (m : ℤ) - q).toNat = m by omega,
        show (q + (m : ℤ) + 1 - q).toNat = m + 1 by omega,
        List.getD_eq_getElem _ _ (show m < (A ++ [L]).length by simp; omega),
        List.getD_eq_getElem _ _ (show m + 1 < (A ++ [L]).length by simpa using hm)]
      exact List.isChain_iff_getElem.1 hc m (by simpa using hm)
  rw [strandsLeft, key, Set.ncard_coe_finset, Int.card_Ico]
  omega

namespace ColumnRun

variable {N : ℕ} {U T : ℤ → ℤ}

/-- A column next to one of the same true height takes the height to its right, and the gap left
of it moves to its right. -/
theorem hop (h : IsColumnState N U T) {b : ℤ} (hb : T (b - 1) = T b) :
    ColumnRun N U T [(b, T (b + 1), U (b + 1) + (U (b - 1) - U b))]
      (update U b (U (b + 1) + (U (b - 1) - U b))) (update T b (T (b + 1))) [] := by
  have hd1 := h.dvd (b - 1)
  have hd2 := h.dvd b
  have hd3 := h.dvd (b + 1)
  have hjb := h.jump b
  have ha := h.antitone (b - 1)
  have hf := h.fall (b - 1)
  simp only [sub_add_cancel] at ha hf
  have hc : ColumnChange N T b (T (b + 1)) :=
    ⟨by rw [abs_sub_comm]; exact hjb, Or.inl ⟨hb, Or.inl rfl⟩⟩
  have he : columnEvent T b (T (b + 1)) = none := by simp [columnEvent, hb]
  have h' : IsColumnState N (update U b (U (b + 1) + (U (b - 1) - U b)))
      (update T b (T (b + 1))) := by
    refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩
    · have := h.antitone c
      have := h.antitone b
      simp only [update_apply]
      split_ifs <;> first
        | linarith
        | omega
        | (subst c; exact le_add_of_nonneg_right (sub_nonneg.2 ha))
        | (obtain rfl : c = b - 1 := by omega
           linarith)
    · have := h.fall c
      have := h.fall b
      simp only [update_apply]
      split_ifs <;> first
        | linarith
        | omega
        | (subst c; exact add_le_add le_rfl (sub_le_iff_le_add'.2 hf))
        | (obtain rfl : c = b - 1 := by omega
           linarith)
    · simp only [update_apply]
      split_ifs with hcb
      · have key := Int.dvd_add hd3 (Int.dvd_sub hd1 hd2)
        rw [hb] at key
        rw [show U (b + 1) + (U (b - 1) - U b) - T (b + 1) =
          U (b + 1) - T (b + 1) + (U (b - 1) - T b - (U b - T b)) by ring]
        exact key
      · exact h.dvd c
    · have := h.jump c
      simp only [update_apply]
      split_ifs <;> first
        | assumption
        | omega
        | (subst c; simp)
        | (obtain rfl : c = b - 1 := by omega
           rw [hb]; exact hjb)
  simpa [he] using ColumnRun.single h hc h'

/-- The gap left of the column `b` is carried past `n` columns without an event. -/
theorem exists_shift (h : IsColumnState N U T) {b : ℤ} (hb : T (b - 1) = T b) (n : ℕ) :
    ∃ ops, ColumnRun N U T ops (shifted U b n (U (b - 1) - U b)) (shifted T b n 0) [] := by
  induction n with
  | zero => exact ⟨[], by simpa using ColumnRun.nil h⟩
  | succ n ih =>
    obtain ⟨ops, hrun⟩ := ih
    have hU1 : shifted U b n (U (b - 1) - U b) (b + n - 1) -
        shifted U b n (U (b - 1) - U b) (b + n) =
        U (b - 1) - U b := by
      simp only [shifted]
      rcases n.eq_zero_or_pos with hn | hn
      · simp [hn]
      · rw [if_pos (by omega), if_neg (by omega), show b + (n : ℤ) - 1 + 1 = b + n by ring]
        ring
    have hT1 : shifted T b n 0 (b + n - 1) = shifted T b n 0 (b + n) := by
      simp only [shifted]
      rcases n.eq_zero_or_pos with hn | hn
      · simpa [hn] using hb
      · rw [if_pos (by omega), if_neg (by omega), show b + (n : ℤ) - 1 + 1 = b + n from
          sub_add_cancel _ _,
          add_zero]
    have hstep := hop hrun.isColumnState_right (b := b + n) hT1
    have e1 : ∀ (V : ℤ → ℤ) (x : ℤ), shifted V b n x (b + n + 1) = V (b + n + 1) := fun V x =>
      if_neg (by omega)
    rw [hU1, e1, e1] at hstep
    refine ⟨ops ++ [(b + n, T (b + n + 1), U (b + n + 1) + (U (b - 1) - U b))], ?_⟩
    rw [shifted_succ, shifted_succ, add_zero]
    simpa using hrun.trans hstep

/-- The gap in front of a level moves to just after one of its entries. -/
theorem exists_insert {q L : ℤ} {A B : List ℤ} (h : IsColumnState N U (placed q (A ++ L :: B)))
    (hh : (A ++ L :: B).head? = some 0) :
    ∃ ops, ColumnRun N U (placed q (A ++ L :: B)) ops
      (shifted U q A.length (U (q - 1) - U q)) (placed (q - 1) (A ++ L :: L :: B)) [] := by
  have hb : placed q (A ++ L :: B) (q - 1) = placed q (A ++ L :: B) q := by
    rw [placed_of_lt _ (by omega)]
    cases A with
    | nil => rw [List.nil_append, placed_cons_self]; simpa using hh.symm
    | cons a A => rw [List.cons_append, placed_cons_self]; simpa using hh.symm
  obtain ⟨ops, hrun⟩ := exists_shift h hb A.length
  exact ⟨ops, shifted_placed_insert hh ▸ hrun⟩

/-- A gap inside a level moves to its right end. -/
theorem exists_delete {q L : ℤ} {A B : List ℤ}
    (h : IsColumnState N U (placed q (A ++ L :: L :: B))) (hl : (L :: B).getLast? = some 0) :
    ∃ ops U', ColumnRun N U (placed q (A ++ L :: L :: B)) ops U' (placed q (A ++ L :: B)) [] ∧
      ∀ c ≤ q + A.length, U' c = U c := by
  have hb : placed q (A ++ L :: L :: B) (q + A.length + 1 - 1) =
      placed q (A ++ L :: L :: B) (q + A.length + 1) := by
    rw [add_sub_cancel_right, placed_append_cons, placed_append_right _ _ (by omega),
      placed_cons_of_lt _ _ (by omega), placed_cons_self]
  obtain ⟨ops, hrun⟩ := exists_shift h hb B.length
  exact ⟨ops, _, shifted_placed_delete hl ▸ hrun, fun c hc => if_neg (by omega)⟩

end ColumnRun

end GlFoam
