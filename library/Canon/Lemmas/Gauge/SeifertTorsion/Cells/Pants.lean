/-
The cellular chains of the pants with coefficients in a representation.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# The cells of the pants

The pants have three boundary circles, each with the nodes `0, …, n` and the arcs from `j` to
`j + 1`, three seams, the `i`-th one from the node `0` of the circle `i` to the node `mid` of the
circle `i - 1`, and two faces: the upper one meets the arcs `j ≥ mid` and the lower one the arcs
`j < mid`.  All cells on the upper face are lifted to one lift of it, so the holonomy `P i` of
the circle `i` sits on its arc `0`, and the lower face says that `P 2 * (P 1 * P 0) = 1`.

* `Gauge.SeifertTorsion.pantsEdgeBoundary`, `Gauge.SeifertTorsion.pantsFaceBoundary`: the
  boundary matrices, over any ring.
* `Gauge.SeifertTorsion.pantsEdgeBoundary_mul_faceBoundary`: they form a complex.
-/

open Matrix

namespace Gauge.SeifertTorsion

variable {n : ℕ} {A : Type*} [Ring A]

/-- The nodes of the pants. -/
abbrev PantsNode (n : ℕ) : Type := Fin 3 × Fin (n + 1)

/-- The edges of the pants: the arcs and the seams. -/
abbrev PantsEdge (n : ℕ) : Type := (Fin 3 × Fin (n + 1)) ⊕ Fin 3

/-- The faces of the pants: the upper one is `true`. -/
abbrev PantsFace : Type := Bool

/-- The lift of the arc `0` of the circle `i` in the boundary of the lower face. -/
def arcPrefix (P : Fin 3 → A) : Fin 3 → A := ![1, P 0, P 1 * P 0]

/-- The lift of the other lower arcs of the circle `i` in the boundary of the lower face. -/
def arcSuffix (P : Fin 3 → A) : Fin 3 → A := ![P 0, P 1 * P 0, 1]

/-- The boundary of the edges of the pants. -/
def pantsEdgeBoundary (P : Fin 3 → A) (mid : Fin (n + 1)) :
    Matrix (PantsNode n) (PantsEdge n) A :=
  of fun x e => match e with
    | .inl (i, j) => (if x = (i, j + 1) then (if j = 0 then P i else 1) else 0) -
        if x = (i, j) then 1 else 0
    | .inr i => (if x = (i - 1, mid) then 1 else 0) - if x = (i, 0) then 1 else 0

/-- The boundary of the two faces of the pants. -/
def pantsFaceBoundary (P : Fin 3 → A) (mid : Fin (n + 1)) :
    Matrix (PantsEdge n) PantsFace A :=
  of fun e f => match e, f with
    | .inl (_, j), true => if mid ≤ j then 1 else 0
    | .inr _, true => 1
    | .inl (i, j), false => if mid ≤ j then 0 else if j = 0 then arcPrefix P i else arcSuffix P i
    | .inr i, false => -arcSuffix P (i - 1)

/-- The lifts along a circle in the lower face. -/
theorem mul_arcPrefix {P : Fin 3 → A} (hP : P 2 * (P 1 * P 0) = 1) (i : Fin 3) :
    P i * arcPrefix P i = arcSuffix P i := by
  fin_cases i
  · simp [arcPrefix, arcSuffix]
  · simp [arcPrefix, arcSuffix]
  · simpa [arcPrefix, arcSuffix] using hP

/-- The lift of a circle starts where the one before it ends. -/
theorem arcPrefix_eq_arcSuffix (P : Fin 3 → A) (i : Fin 3) :
    arcPrefix P i = arcSuffix P (i - 1) := by
  fin_cases i <;> simp [arcPrefix, arcSuffix]

/-- The boundaries of the edges and faces compose to zero. -/
theorem pantsEdgeBoundary_mul_faceBoundary {P : Fin 3 → A} (hP : P 2 * (P 1 * P 0) = 1)
    {mid : Fin (n + 1)} (hmid : mid ≠ 0) :
    pantsEdgeBoundary P mid * pantsFaceBoundary P mid = 0 := by
  ext ⟨i, j⟩ f
  have hn : n ≠ 0 := fun h => hmid (Fin.ext (by have := mid.isLt; simp; omega))
  have hsum : ∀ g : Fin 3 → A,
      ∑ k : Fin 3, ((if ((i, j) : PantsNode n) = (k - 1, mid) then (1 : A) else 0) -
        if ((i, j) : PantsNode n) = (k, 0) then 1 else 0) * g k =
      (if j = mid then g (i + 1) else 0) - if j = 0 then g i else 0 := by
    intro g
    rw [Fin.sum_univ_three]
    fin_cases i <;> by_cases h1 : j = mid <;> by_cases h2 : j = 0 <;>
      simp [h1, h2, hmid, Ne.symm hmid, show (-1 : Fin 3) = 2 from rfl]
  have harc : ∀ g : Fin 3 × Fin (n + 1) → A,
      ∑ e : Fin 3 × Fin (n + 1), ((if ((i, j) : PantsNode n) = (e.1, e.2 + 1) then
          (if e.2 = 0 then P e.1 else (1 : A)) else 0) -
        if ((i, j) : PantsNode n) = (e.1, e.2) then 1 else 0) * g e =
      (if j - 1 = 0 then P i else 1) * g (i, j - 1) - g (i, j) := by
    intro g
    simp only [sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single (i, j - 1)]
      · simp only [Prod.mk.injEq, true_and, if_pos (sub_add_cancel j 1).symm]
      · rintro ⟨k, l⟩ - hne
        rw [if_neg, zero_mul]
        rintro h
        simp only [Prod.mk.injEq] at h
        refine hne (Prod.ext h.1.symm ?_)
        show l = j - 1
        rw [h.2, add_sub_cancel_right]
      · simp
    · simp
  have hpred : (j = 0 ∧ j - 1 = Fin.last n) ∨ ∃ k : Fin n, j = k.succ ∧ j - 1 = k.castSucc := by
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · exact Or.inl ⟨rfl, sub_eq_iff_eq_add.2 (Fin.last_add_one n).symm⟩
    · exact Or.inr ⟨k, rfl, sub_eq_iff_eq_add.2 (Fin.coeSucc_eq_succ (a := k)).symm⟩
  have hstep : mid ≤ j - 1 ↔ (mid < j ∨ j = 0) := by
    rcases hpred with ⟨rfl, h⟩ | ⟨k, rfl, h⟩ <;> rw [h]
    · simp [Fin.le_last]
    · simp [Fin.le_castSucc_iff, Fin.succ_ne_zero]
  have hle : mid ≤ j ↔ (mid < j ∨ j = mid) := by
    rw [le_iff_lt_or_eq, eq_comm (a := mid)]
  rw [Matrix.mul_apply, Fintype.sum_sum_type, zero_apply]
  cases f <;> simp only [pantsEdgeBoundary, pantsFaceBoundary, of_apply]
  · rw [harc (fun e => if mid ≤ e.2 then 0 else if e.2 = 0 then arcPrefix P e.1
        else arcSuffix P e.1), hsum fun k => -arcSuffix P (k - 1)]
    simp only [add_sub_cancel_right, ← arcPrefix_eq_arcSuffix]
    simp only [hstep, hle]
    by_cases h0 : j = 0
    · subst h0
      simp [Ne.symm hmid, hn]
    · by_cases h1 : j = mid
      · rw [h1] at h0 hstep ⊢
        by_cases h2 : mid - 1 = 0 <;> simp [h0, h2, mul_arcPrefix hP]
      · by_cases h2 : j - 1 = 0 <;> by_cases h3 : mid < j <;>
          simp [h0, h1, h2, h3, mul_arcPrefix hP]
  · rw [harc (fun e => if mid ≤ e.2 then 1 else 0), hsum fun _ => 1]
    simp only [hstep, hle]
    by_cases h0 : j = 0
    · subst h0
      simp [Ne.symm hmid, hn]
    · by_cases h1 : j = mid
      · rw [h1] at h0 hstep ⊢
        simp [h0]
      · by_cases h3 : mid < j
        · have h2 : j - 1 ≠ 0 := fun h => by
            have h5 := hstep.2 (Or.inl h3)
            rw [h] at h5
            exact hmid (Fin.le_zero_iff.1 h5)
          simp [h0, h1, h2, h3]
        · simp [h0, h1, h3]

end Gauge.SeifertTorsion
