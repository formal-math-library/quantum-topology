import Canon.Lemmas.ToricCode.SpaceTime
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Displacements in the history graph of the torus

The displacement between two vertices of the history graph has a number of steps, counted the
short way round the torus.  A trail has at least as many edges as its displacement has steps, and a
trail of two edges has a displacement of two steps.
-/

open Finset EdgeTrail TorusChain

namespace FurtherTheorems.ToricThreshold

variable {L T : ℕ}

/-- The position of a vertex of the history graph, the time being an integer. -/
def position (x : Site L × Fin (T + 1)) : ZMod L × ZMod L × ℤ := (x.1.1, x.1.2, (x.2 : ℕ))

/-- The number of unit steps of a displacement. -/
def numSteps (g : ZMod L × ZMod L × ℤ) : ℕ :=
  g.1.valMinAbs.natAbs + g.2.1.valMinAbs.natAbs + g.2.2.natAbs

/-- The unit steps along the two directions of the torus and in time. -/
def unitStep (L : ℕ) (i : Fin 3) : ZMod L × ZMod L × ℤ :=
  ![(1, 0, 0), (0, 1, 0), (0, 0, 1)] i

/-- The direction of an edge of the history graph. -/
def direction : History L T → Fin 3
  | .inl (e, _) => e.2.castSucc
  | .inr _ => 2

/-- Different vertices have different positions. -/
theorem position_injective : Function.Injective (position : Site L × Fin (T + 1) → _) := by
  rintro ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩ h
  simp only [position, Prod.mk.injEq, Nat.cast_inj] at h
  simp [h.1, h.2.1, Fin.ext_iff, h.2.2]

/-- An edge leads from its first endpoint to its second by the unit step in its direction. -/
theorem position_histTgt (e : History L T) :
    position (histTgt tgt e) = position (histSrc src e) + unitStep L (direction e) := by
  rcases e with ⟨⟨⟨i, j⟩, b⟩, k⟩ | ⟨⟨i, j⟩, k⟩
  · fin_cases b <;> simp [position, histTgt, histSrc, tgt, src, unitStep, direction]
  · simp [position, histTgt, histSrc, unitStep, direction]

/-- An edge is determined by its first endpoint and its direction. -/
theorem eq_of_histSrc_eq {a b : History L T} (h : histSrc src a = histSrc src b)
    (h' : direction a = direction b) : a = b := by
  rcases a with ⟨⟨v, i⟩, k⟩ | ⟨v, k⟩ <;> rcases b with ⟨⟨w, j⟩, l⟩ | ⟨w, l⟩ <;>
    simp_all [histSrc, direction, Fin.ext_iff, src] <;> omega

/-- Steps add up to at most the sum of their numbers. -/
theorem numSteps_add_le (g h : ZMod L × ZMod L × ℤ) :
    numSteps (g + h) ≤ numSteps g + numSteps h := by
  have h1 := (ZMod.natAbs_valMinAbs_add_le g.1 h.1).trans (Int.natAbs_add_le _ _)
  have h2 := (ZMod.natAbs_valMinAbs_add_le g.2.1 h.2.1).trans (Int.natAbs_add_le _ _)
  have h3 := Int.natAbs_add_le g.2.2 h.2.2
  simp only [numSteps, Prod.fst_add, Prod.snd_add]
  omega

/-- The opposite displacement has as many steps. -/
theorem numSteps_neg (g : ZMod L × ZMod L × ℤ) : numSteps (-g) = numSteps g := by
  simp [numSteps, ZMod.natAbs_valMinAbs_neg]

/-- On a torus of length at least four, two unit steps are never shorter, unless they are
opposite. -/
theorem numSteps_unitStep (hL : 4 ≤ L) (i j : Fin 3) :
    numSteps (unitStep L i) = 1 ∧ numSteps (unitStep L i + unitStep L j) = 2 ∧
      (i ≠ j → numSteps (unitStep L i - unitStep L j) = 2) := by
  have h1 : (1 : ZMod L).valMinAbs = 1 := by
    exact_mod_cast ZMod.valMinAbs_natCast_of_le_half (n := L) (a := 1) (by omega)
  have h2 : (1 + 1 : ZMod L).valMinAbs = 2 := by
    rw [one_add_one_eq_two]
    exact_mod_cast ZMod.valMinAbs_natCast_of_le_half (n := L) (a := 2) (by omega)
  have h3 : (-1 : ZMod L).valMinAbs.natAbs = 1 := by rw [ZMod.natAbs_valMinAbs_neg, h1]; rfl
  fin_cases i <;> fin_cases j <;> simp [numSteps, unitStep, h1, h2, h3]

/-- The displacement along an edge is its unit step or the opposite one. -/
theorem position_other_sub (e : History L T) {x : Site L × Fin (T + 1)}
    (h : histSrc src e = x ∨ histTgt tgt e = x) :
    position (other (histSrc src) (histTgt tgt) e x) - position x = unitStep L (direction e) ∧
        histSrc src e = x ∨
      position (other (histSrc src) (histTgt tgt) e x) - position x = -unitStep L (direction e) ∧
        histTgt tgt e = x := by
  by_cases hs : histSrc src e = x
  · exact Or.inl ⟨by rw [other, if_pos hs, position_histTgt, hs, add_sub_cancel_left], hs⟩
  · have ht := h.resolve_left hs
    exact Or.inr ⟨by rw [other, if_neg hs, ← ht, position_histTgt]; abel, ht⟩

/-- A trail has at least as many edges as its displacement has steps. -/
theorem numSteps_le_length (hL : 4 ≤ L) {x u : Site L × Fin (T + 1)} {l : List (History L T)}
    (h : IsWalk (histSrc src) (histTgt tgt) x l u) :
    numSteps (position u - position x) ≤ l.length := by
  induction l generalizing x with
  | nil =>
    obtain rfl : x = u := h
    simp [numSteps]
  | cons e l ih =>
    obtain ⟨he, h⟩ := h
    have h1 : numSteps (position (other (histSrc src) (histTgt tgt) e x) - position x) = 1 := by
      rcases position_other_sub e he with h | h <;> rw [h.1]
      · exact (numSteps_unitStep hL _ 0).1
      · rw [numSteps_neg, (numSteps_unitStep hL _ 0).1]
    have h2 := numSteps_add_le (position u - position (other (histSrc src) (histTgt tgt) e x))
      (position (other (histSrc src) (histTgt tgt) e x) - position x)
    rw [sub_add_sub_cancel] at h2
    have := ih h
    rw [List.length_cons]
    omega

/-- The displacement of a trail of two edges has two steps. -/
theorem numSteps_of_pair (hL : 4 ≤ L) {x u : Site L × Fin (T + 1)} {a b : History L T}
    (h : IsWalk (histSrc src) (histTgt tgt) x [a, b] u) (hab : a ≠ b) :
    numSteps (position u - position x) = 2 := by
  obtain ⟨ha, hb, hu⟩ := h
  set v := other (histSrc src) (histTgt tgt) a x with hv
  replace hu : other (histSrc src) (histTgt tgt) b v = u := hu
  rw [← hu, ← sub_add_sub_cancel _ (position v)]
  rcases position_other_sub a ha with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases position_other_sub b hb with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> rw [h1, h2]
  · exact (numSteps_unitStep hL _ _).2.1
  · have hd : direction a ≠ direction b := fun hd => hab <| eq_of_histSrc_eq
      (position_injective (by
        rw [h1', ← add_left_inj (unitStep L (direction b)), ← position_histTgt b, h2', ← hd, ← h1,
          add_sub_cancel])) hd
    rw [neg_add_eq_sub]
    exact (numSteps_unitStep hL _ _).2.2 hd
  · have hd : direction b ≠ direction a := fun hd => hab <| eq_of_histSrc_eq
      (position_injective (by
        rw [h2', ← sub_eq_zero, ← sub_sub_sub_cancel_right _ _ (position x), h1, ← h1',
          position_histTgt a, sub_add_cancel_left, sub_self])) hd.symm
    rw [← sub_eq_add_neg]
    exact (numSteps_unitStep hL _ _).2.2 hd
  · rw [← neg_add, numSteps_neg]
    exact (numSteps_unitStep hL _ _).2.1

end FurtherTheorems.ToricThreshold
