import Canon.Lemmas.Hecke.Seminormal.Module
import Mathlib.Logic.Relation

/-!
# Standard fillings are connected by exchanges of consecutive entries

Any two standard fillings of a finite set of cells can be joined by a chain of standard
fillings in which each is obtained from the preceding one by exchanging two consecutive entries
(`HeckeAlgebraB.Seminormal.conn_all`). The proof moves the cell that carries the last entry on
which the two fillings differ to its place, one step at a time; the cells it passes are
incomparable with it.
-/

namespace HeckeAlgebraB

namespace Seminormal

open TensorRep

variable {D : Finset (ℕ × ℕ)} {m : ℕ}

/-- Two standard fillings are neighbours when the second is the first with two consecutive
entries exchanged. -/
def Step (t t' : Std D m) : Prop :=
  ∃ i : Fin (m - 1), t'.1 = t.1 ∘ Equiv.swap (posL i) (posR i)

/-- The neighbour relation of standard fillings is symmetric. -/
theorem Step.symm {t t' : Std D m} (h : Step t t') : Step t' t := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, by rw [hi, comp_swap_swap]⟩

/-- Two standard fillings are connected when a chain of neighbours joins them. -/
def Conn (t t' : Std D m) : Prop := Relation.ReflTransGen Step t t'

/-- Connectedness of standard fillings is symmetric. -/
theorem Conn.symm {t t' : Std D m} (h : Conn t t') : Conn t' t := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih

/-- Two standard fillings that agree from the position `r` on are connected. -/
theorem conn_of_agree (r : ℕ) (hr : r ≤ m) (s t : Std D m)
    (h : ∀ l : Fin m, r ≤ l.val → s.1 l = t.1 l) : Conn t s := by
  induction r generalizing t with
  | zero =>
    have : s = t := Subtype.ext (funext fun l => h l (Nat.zero_le _))
    rw [this]
    exact Relation.ReflTransGen.refl
  | succ r ih =>
    -- the cell `c` of `s` at the position `r` sits in `t` at a position `j ≤ r`
    have hrm : r < m := hr
    obtain ⟨j, hj⟩ := (t.2.mem_iff (s.1 ⟨r, hrm⟩)).1 (s.2.mem ⟨r, hrm⟩)
    have hjr : j.val ≤ r := by
      by_contra hcon
      have h1 := h j (by omega)
      rw [hj] at h1
      have := s.2.injective h1
      rw [Fin.ext_iff] at this
      simp only at this
      omega
    -- induction on the distance between `j` and `r`
    obtain ⟨d, hd⟩ : ∃ d, d = r - j.val := ⟨_, rfl⟩
    induction d generalizing t j with
    | zero =>
      refine ih (by omega) t fun l hl => ?_
      rcases Nat.eq_or_lt_of_le hl with hl' | hl'
      · have hlj : l = j := by
          rw [Fin.ext_iff]
          omega
        have hl'' : l = ⟨r, hrm⟩ := by
          rw [Fin.ext_iff]
          exact hl'.symm
        rw [hlj, hj, ← hl'', hlj]
      · exact h l hl'
    | succ d ihd =>
      have hj1 : j.val + 1 < m := by omega
      have hjm : j.val < m - 1 := by omega
      set i : Fin (m - 1) := ⟨j.val, hjm⟩ with hi
      have hL : (posL i : Fin m) = j := rfl
      have hRv : (posR i : Fin m).val = j.val + 1 := rfl
      -- the cell after `c` in `t` is not above `c`
      have hnle : ¬ t.1 (posL i) ≤ t.1 (posR i) := by
        intro hle
        obtain ⟨l', hl'⟩ := (s.2.mem_iff (t.1 (posR i))).1 (t.2.mem (posR i))
        have hl'r : l'.val < r := by
          by_contra hcon
          rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hcon) with he | hlt
          · have : l' = ⟨r, hrm⟩ := by
              rw [Fin.ext_iff]
              exact he.symm
            rw [this, ← hj] at hl'
            have := t.2.injective hl'
            rw [Fin.ext_iff, hRv] at this
            omega
          · have h1 := h l' (by omega)
            rw [hl'] at h1
            have := t.2.injective h1
            rw [Fin.ext_iff, hRv] at this
            omega
        rw [hL, hj, ← hl'] at hle
        have := s.2.mono _ _ hle
        rw [Fin.le_def] at this
        simp only at this
        omega
      have hs' : IsStd D (t.1 ∘ Equiv.swap (posL i) (posR i)) :=
        t.2.comp_swap (posR_val_eq i) hnle
      have hstep : Step t ⟨_, hs'⟩ := ⟨i, rfl⟩
      refine Relation.ReflTransGen.head hstep ?_
      refine ihd ⟨_, hs'⟩ (fun l hl => ?_) (posR i) ?_ (by rw [hRv]; omega) (by rw [hRv]; omega)
      · have h1 : l ≠ posL i := fun e => by
          rw [e, hL] at hl
          omega
        have h2 : l ≠ posR i := fun e => by
          rw [e, hRv] at hl
          omega
        rw [h l hl]
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
      · simp only [Function.comp_apply, Equiv.swap_apply_right]
        rw [hL, hj]

/-- Any two standard fillings of a finite set of cells are connected by exchanges of
consecutive entries. -/
theorem conn_all (s t : Std D m) : Conn t s :=
  conn_of_agree m le_rfl s t fun l hl => absurd l.isLt (by omega)

end Seminormal

end HeckeAlgebraB
