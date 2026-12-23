/-
Lemmas only: the Alexander grading of a component that is one rectangle.
-/
import Canon.Lemmas.Grid.AlexanderIntegral

/-!
# A component of two columns

A component of a grid diagram through two columns `a < b` is a rectangle with rows `p < q`.  Its
Alexander grading at a state is the number of points of the state in the rectangle less half the
number of the decorations inside and one, if its `X`s are on the rising diagonal, and the opposite
less one otherwise.

## Main results

* `FloerLinks.GrigsbyNi.alexander_rectangle_rising`,
  `FloerLinks.GrigsbyNi.alexander_rectangle_falling`
-/

open Finset Grid Equiv

namespace FloerLinks.GrigsbyNi

variable {n : ℕ}

/-- The number of the points `(i, x i)` of a state in the rectangle. -/
def rectPoints (a b p q : Fin n) (x : Perm (Fin n)) : ℕ :=
  (univ.filter fun i => a < i ∧ i ≤ b ∧ p < x i ∧ x i ≤ q).card

/-- The number of the decorations `(j, σ j)` strictly inside the rectangle. -/
def rectMarks (a b p q : Fin n) (σ : Perm (Fin n)) : ℕ :=
  (univ.filter fun j => a < j ∧ j < b ∧ p < σ j ∧ σ j < q).card

variable {a b p q : Fin n} {P Q : Perm (Fin n)}

/-- The pairing of a state with the corners of a rectangle. -/
theorem symPairCount_state_rectangle (hab : a < b) (hpq : p < q) (hPa : P a = p) (hPb : P b = q)
    (hQa : Q a = q) (hQb : Q b = p) (x : Perm (Fin n)) :
    symPairCount (statePointsB x) (markPoints P {a, b}) -
      symPairCount (statePointsB x) (markPoints Q {a, b}) = 2 * rectPoints a b p q x := by
  simp only [symPairCount, pairCount_statePoints_markPoints, pairCount_markPoints_statePoints,
    Finset.sum_pair hab.ne, hPa, hPb, hQa, hQb, rectPoints, natCast_card_filter,
    mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fin.le_def, Fin.lt_def] at hab hpq ⊢
  by_cases h1 : (a : ℕ) < i <;> by_cases h2 : (i : ℕ) ≤ b <;> by_cases h3 : (p : ℕ) < x i <;>
    by_cases h4 : (x i : ℕ) ≤ q <;> omega

/-- The pairing of the decorations with the corners of a rectangle on which they have two. -/
theorem symPairCount_marks_rectangle_same (hab : a < b) (hpq : p < q) (hPa : P a = p)
    (hPb : P b = q) (hQa : Q a = q) (hQb : Q b = p) {σ : Perm (Fin n)} (ha : σ a = p)
    (hb : σ b = q) :
    symPairCount (markPoints σ univ) (markPoints P {a, b}) -
      symPairCount (markPoints σ univ) (markPoints Q {a, b}) =
        2 * rectMarks a b p q σ + 2 := by
  have h1 : ∑ j, ((if j = a then 1 else 0) + if j = b then 1 else 0 : ℤ) = 2 := by
    simp [sum_add_distrib]
  rw [show 2 * (rectMarks a b p q σ : ℤ) + 2 =
    2 * (rectMarks a b p q σ : ℤ) + ∑ j, ((if j = a then 1 else 0) + if j = b then 1 else 0) by
    rw [h1]]
  simp only [symPairCount, pairCount_markPoints_markPoints, Finset.sum_pair hab.ne, hPa, hPb, hQa,
    hQb, rectMarks, natCast_card_filter, mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases ja : j = a
  · subst ja
    simp [ha, hab, hab.not_gt, hab.ne, hpq, hpq.not_gt]
  by_cases jb : j = b
  · subst jb
    simp [hb, hab, hab.not_gt, hab.ne', hpq, hpq.not_gt]
  have e1 : σ j ≠ p := fun h => ja (σ.injective (h.trans ha.symm))
  have e2 : σ j ≠ q := fun h => jb (σ.injective (h.trans hb.symm))
  simp only [if_neg ja, if_neg jb]
  simp only [ne_eq, Fin.ext_iff, Fin.lt_def] at ja jb e1 e2 hab hpq ⊢
  by_cases g1 : (a : ℕ) < j <;> by_cases g2 : (j : ℕ) < b <;> by_cases g3 : (p : ℕ) < σ j <;>
    by_cases g4 : (σ j : ℕ) < q <;> omega

/-- The pairing of the decorations with the corners of a rectangle on which they have the other
two. -/
theorem symPairCount_marks_rectangle_other (hab : a < b) (hpq : p < q) (hPa : P a = p)
    (hPb : P b = q) (hQa : Q a = q) (hQb : Q b = p) {σ : Perm (Fin n)} (ha : σ a = q)
    (hb : σ b = p) :
    symPairCount (markPoints σ univ) (markPoints P {a, b}) -
      symPairCount (markPoints σ univ) (markPoints Q {a, b}) =
        2 * rectMarks a b p q σ := by
  simp only [symPairCount, pairCount_markPoints_markPoints, Finset.sum_pair hab.ne, hPa, hPb, hQa,
    hQb, rectMarks, natCast_card_filter, mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases ja : j = a
  · subst ja
    simp [ha, hab, hab.not_gt, hpq, hpq.not_gt]
  by_cases jb : j = b
  · subst jb
    simp [hb, hab, hab.not_gt, hpq, hpq.not_gt]
  have e1 : σ j ≠ q := fun h => ja (σ.injective (h.trans ha.symm))
  have e2 : σ j ≠ p := fun h => jb (σ.injective (h.trans hb.symm))
  simp only [ne_eq, Fin.ext_iff, Fin.lt_def] at ja jb e1 e2 hab hpq ⊢
  by_cases g1 : (a : ℕ) < j <;> by_cases g2 : (j : ℕ) < b <;> by_cases g3 : (p : ℕ) < σ j <;>
    by_cases g4 : (σ j : ℕ) < q <;> omega

variable {G : Diagram n} {c : G.Component}

/-- **The rectangle with its `X`s on the rising diagonal.** -/
theorem alexander_rectangle_rising (hab : a < b) (hpq : p < q) (hc : G.columns c = {a, b})
    (hXa : G.X a = p) (hXb : G.X b = q) (hOa : G.O a = q) (hOb : G.O b = p)
    (x : Perm (Fin n)) :
    G.alexander x c = rectPoints a b p q x -
      ((rectMarks a b p q G.X : ℚ) + rectMarks a b p q G.O) / 2 - 1 := by
  have hn : G.numO c = 2 := by rw [Diagram.numO, hc, card_pair hab.ne]
  rw [Diagram.alexander, hc, hn, symPairCount_state_rectangle hab hpq hXa hXb hOa hOb,
    symPairCount_marks_rectangle_same hab hpq hXa hXb hOa hOb hXa hXb,
    symPairCount_marks_rectangle_other hab hpq hXa hXb hOa hOb hOa hOb, Rat.mkRat_eq_div]
  push_cast
  ring

/-- **The rectangle with its `X`s on the falling diagonal.** -/
theorem alexander_rectangle_falling (hab : a < b) (hpq : p < q) (hc : G.columns c = {a, b})
    (hXa : G.X a = q) (hXb : G.X b = p) (hOa : G.O a = p) (hOb : G.O b = q)
    (x : Perm (Fin n)) :
    G.alexander x c =
      ((rectMarks a b p q G.X : ℚ) + rectMarks a b p q G.O) / 2 - rectPoints a b p q x := by
  have hn : G.numO c = 2 := by rw [Diagram.numO, hc, card_pair hab.ne]
  have e1 := symPairCount_state_rectangle hab hpq hOa hOb hXa hXb x
  have e2 := symPairCount_marks_rectangle_other hab hpq hOa hOb hXa hXb hXa hXb
  have e3 := symPairCount_marks_rectangle_same hab hpq hOa hOb hXa hXb hOa hOb
  rw [Diagram.alexander, hc, hn, ← neg_sub (symPairCount _ (markPoints G.O {a, b})), e1,
    ← neg_sub (symPairCount (markPoints G.X univ) (markPoints G.O {a, b})), e2,
    ← neg_sub (symPairCount (markPoints G.O univ) (markPoints G.O {a, b})), e3, Rat.mkRat_eq_div]
  push_cast
  ring

end FloerLinks.GrigsbyNi
