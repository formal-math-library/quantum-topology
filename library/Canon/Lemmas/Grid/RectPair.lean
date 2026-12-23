/-
Pairs of empty rectangles on a toroidal grid that can be juxtaposed, in terms of columns.
-/
import Canon.Lemmas.Grid.Arc
import Mathlib.GroupTheory.Perm.Basic

/-!
# Juxtaposed pairs of empty rectangles, by columns

A rectangle starting at a grid state `x` is determined by the vertical circles `a ≠ b` of its
left and right sides: its lower left corner is `(a, x a)`, its upper right corner `(b, x b)` and
it ends at `x * Equiv.swap a b`. A pair of rectangles that can be juxtaposed, the second starting
where the first ends, is therefore given by `x` and four columns `a₁ b₁ a₂ b₂`.

This file proves the combinatorial heart of `∂ ∘ ∂ = 0` for the grid complex (Proposition 2.10 of
Manolescu, Ozsváth, Szabó and Thurston): if both rectangles are empty and the pair does not
return to `x`, there is exactly one other way `Grid.flipCols` of cutting the same domain into two
empty rectangles. When the two rectangles have no column in common, one takes them in the other
order; when they share one column, the domain is an L-shaped hexagon and one cuts it along the
other line through its reflex corner.
-/

namespace Grid

variable {n : ℕ}

/-- The state `x * Equiv.swap a b` takes at `a` the value of `x` at `b`. -/
theorem mul_swap_apply_left (x : Equiv.Perm (Fin n)) (a b : Fin n) :
    (x * Equiv.swap a b) a = x b := by
  simp

/-- The state `x * Equiv.swap a b` takes at `b` the value of `x` at `a`. -/
theorem mul_swap_apply_right (x : Equiv.Perm (Fin n)) (a b : Fin n) :
    (x * Equiv.swap a b) b = x a := by
  simp

/-- The state `x * Equiv.swap a b` agrees with `x` away from `a` and `b`. -/
theorem mul_swap_apply_of_ne (x : Equiv.Perm (Fin n)) {a b i : Fin n} (h1 : i ≠ a) (h2 : i ≠ b) :
    (x * Equiv.swap a b) i = x i := by
  simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- `EmptyAt x a b`: no point of the state `x` lies in the interior of the rectangle that starts
at `x` and has its left side on the vertical circle `a` and its right side on `b`. -/
def EmptyAt (x : Equiv.Perm (Fin n)) (a b : Fin n) : Prop :=
  ∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)

/-! ### The second rectangle starts at the upper left corner of the first -/

section UpperLeft

variable {x : Equiv.Perm (Fin n)} {a b p : Fin n}

/-- If the second rectangle sits on top of the first, sharing its left side, the row of its upper
right corner is not between the rows of the first rectangle. -/
theorem EmptyAt.row_of_left_left (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) a p) :
    InOpenArc (x b) (x a) (x p) := by
  have hc : x a ≠ x b := fun h => hab (x.injective h)
  have hqa : x p ≠ x a := fun h => hpa (x.injective h)
  have hqb : x p ≠ x b := fun h => hpb (x.injective h)
  rcases inOpenArc_total hc hqa hqb with h | h
  · exfalso
    rcases inOpenArc_total hab hpa hpb with h' | h'
    · exact h1 p h' h
    · have h3 := h2 b (inOpenArc_rotate.1 h')
      rw [mul_swap_apply_left, mul_swap_apply_of_ne x hpa hpb, mul_swap_apply_right] at h3
      exact h3 (inOpenArc_rotate.1 h)
  · exact h

/-- Second rectangle on top of the first, sharing its left side and narrower: cutting the
L-shaped domain vertically gives two empty rectangles. -/
theorem EmptyAt.flip_left_left_of_inOpenArc (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) a p) (hsub : InOpenArc a b p) :
    EmptyAt x a p ∧ EmptyAt (x * Equiv.swap a p) p b := by
  have S' : InOpenArc (x a) (x p) (x b) :=
    inOpenArc_rotate.1 (h1.row_of_left_left hab hpa hpb h2)
  unfold EmptyAt at h2
  rw [mul_swap_apply_left, mul_swap_apply_of_ne x hpa hpb] at h2
  refine ⟨?_, ?_⟩
  · intro i hi hj
    rcases (S'.split (x i)).1 hj with h | h | h
    · exact h1 i (hsub.mono_left hi) h
    · rw [x.injective h] at hi
      exact hsub.not_swap hi
    · refine h2 i hi ?_
      rw [mul_swap_apply_of_ne x hi.ne_left (fun hh => h.ne_left (by rw [hh]))]
      exact h
  · unfold EmptyAt
    rw [mul_swap_apply_right, mul_swap_apply_of_ne x hab.symm hpb.symm]
    intro i hi hj
    have hi' : InOpenArc a b i := hsub.mono_right hi
    rw [mul_swap_apply_of_ne x hi'.ne_left hi.ne_left] at hj
    exact h1 i hi' hj

/-- Second rectangle on top of the first, sharing its left side and wider: cutting the L-shaped
domain vertically gives two empty rectangles. -/
theorem EmptyAt.flip_left_left_of_not_inOpenArc (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) a p) (hsub : ¬ InOpenArc a b p) :
    EmptyAt x b p ∧ EmptyAt (x * Equiv.swap b p) a b := by
  have S' : InOpenArc (x a) (x p) (x b) :=
    inOpenArc_rotate.1 (h1.row_of_left_left hab hpa hpb h2)
  have hsub' : InOpenArc a p b :=
    inOpenArc_rotate.1 ((inOpenArc_total hab hpa hpb).resolve_left hsub)
  unfold EmptyAt at h2
  rw [mul_swap_apply_left, mul_swap_apply_of_ne x hpa hpb] at h2
  refine ⟨?_, ?_⟩
  · intro i hi hj
    have hi' : InOpenArc a p i := hsub'.mono_right hi
    refine h2 i hi' ?_
    rw [mul_swap_apply_of_ne x hi'.ne_left hi.ne_left]
    exact hj
  · unfold EmptyAt
    rw [mul_swap_apply_of_ne x hab hpa.symm, mul_swap_apply_left]
    intro i hi hj
    have hip : i ≠ p := fun hh => hsub (hh ▸ hi)
    rw [mul_swap_apply_of_ne x hi.ne_right hip] at hj
    rcases (S'.split (x i)).1 hj with h | h | h
    · exact h1 i hi h
    · exact hi.ne_right (x.injective h)
    · refine h2 i (hsub'.mono_left hi) ?_
      rw [mul_swap_apply_of_ne x hi.ne_left hi.ne_right]
      exact h

end UpperLeft

/-! ### The second rectangle ends at the lower right corner of the first -/

section LowerRight

variable {x : Equiv.Perm (Fin n)} {a b p : Fin n}

/-- If the second rectangle hangs below the first, sharing its right side, the row of its lower
left corner is not between the rows of the first rectangle. -/
theorem EmptyAt.row_of_right_right (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) p b) :
    InOpenArc (x b) (x a) (x p) := by
  have hc : x a ≠ x b := fun h => hab (x.injective h)
  have hqa : x p ≠ x a := fun h => hpa (x.injective h)
  have hqb : x p ≠ x b := fun h => hpb (x.injective h)
  rcases inOpenArc_total hc hqa hqb with h | h
  · exfalso
    rcases inOpenArc_total hab hpa hpb with h' | h'
    · exact h1 p h' h
    · have h3 := h2 a (inOpenArc_rotate.1 (inOpenArc_rotate.1 h'))
      rw [mul_swap_apply_of_ne x hpa hpb, mul_swap_apply_right x a b,
        mul_swap_apply_left x a b] at h3
      exact h3 (inOpenArc_rotate.1 (inOpenArc_rotate.1 h))
  · exact h

/-- Second rectangle below the first, sharing its right side and narrower: cutting the L-shaped
domain vertically gives two empty rectangles. -/
theorem EmptyAt.flip_right_right_of_inOpenArc (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) p b) (hsub : InOpenArc a b p) :
    EmptyAt x p b ∧ EmptyAt (x * Equiv.swap p b) a p := by
  have T : InOpenArc (x p) (x b) (x a) :=
    inOpenArc_rotate.1 (inOpenArc_rotate.1 (h1.row_of_right_right hab hpa hpb h2))
  unfold EmptyAt at h2
  rw [mul_swap_apply_of_ne x hpa hpb, mul_swap_apply_right x a b] at h2
  refine ⟨?_, ?_⟩
  · intro i hi hj
    have hi' : InOpenArc a b i := hsub.mono_right hi
    rcases (T.split (x i)).1 hj with h | h | h
    · refine h2 i hi ?_
      rw [mul_swap_apply_of_ne x hi'.ne_left hi'.ne_right]
      exact h
    · exact hi'.ne_left (x.injective h)
    · exact h1 i hi' h
  · unfold EmptyAt
    rw [mul_swap_apply_of_ne x hpa.symm hab, mul_swap_apply_left x p b]
    intro i hi hj
    have hi' : InOpenArc a b i := hsub.mono_left hi
    rw [mul_swap_apply_of_ne x hi.ne_right hi'.ne_right] at hj
    exact h1 i hi' hj

/-- Second rectangle below the first, sharing its right side and wider: cutting the L-shaped
domain vertically gives two empty rectangles. -/
theorem EmptyAt.flip_right_right_of_not_inOpenArc (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) p b) (hsub : ¬ InOpenArc a b p) :
    EmptyAt x p a ∧ EmptyAt (x * Equiv.swap p a) a b := by
  have T : InOpenArc (x p) (x b) (x a) :=
    inOpenArc_rotate.1 (inOpenArc_rotate.1 (h1.row_of_right_right hab hpa hpb h2))
  have hsub' : InOpenArc p b a :=
    inOpenArc_rotate.1 (inOpenArc_rotate.1 ((inOpenArc_total hab hpa hpb).resolve_left hsub))
  unfold EmptyAt at h2
  rw [mul_swap_apply_of_ne x hpa hpb, mul_swap_apply_right x a b] at h2
  refine ⟨?_, ?_⟩
  · intro i hi hj
    have hi' : InOpenArc p b i := hsub'.mono_left hi
    refine h2 i hi' ?_
    rw [mul_swap_apply_of_ne x hi.ne_right hi'.ne_right]
    exact hj
  · unfold EmptyAt
    rw [mul_swap_apply_right x p a, mul_swap_apply_of_ne x hpb.symm hab.symm]
    intro i hi hj
    have hip : i ≠ p := fun hh => hsub (hh ▸ hi)
    rw [mul_swap_apply_of_ne x hip hi.ne_left] at hj
    rcases (T.split (x i)).1 hj with h | h | h
    · refine h2 i (hsub'.mono_right hi) ?_
      rw [mul_swap_apply_of_ne x hi.ne_left hi.ne_right]
      exact h
    · exact hi.ne_left (x.injective h)
    · exact h1 i hi h

end LowerRight

/-! ### The second rectangle starts at the lower right corner of the first -/

section RightLeft

variable {x : Equiv.Perm (Fin n)} {a b p : Fin n}

/-- If the second rectangle lies to the right of the first, sharing its lower side, the column of
its upper right corner is not between the columns of the first rectangle. -/
theorem EmptyAt.col_of_right_left (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) b p) :
    InOpenArc b a p := by
  have hc : x a ≠ x b := fun h => hab (x.injective h)
  have hqa : x p ≠ x a := fun h => hpa (x.injective h)
  have hqb : x p ≠ x b := fun h => hpb (x.injective h)
  rcases inOpenArc_total hab hpa hpb with h' | h'
  · exfalso
    rcases inOpenArc_total hc hqa hqb with h | h
    · exact h1 p h' h
    · have h3 := h2 a (inOpenArc_rotate.1 h')
      rw [mul_swap_apply_right x a b, mul_swap_apply_of_ne x hpa hpb,
        mul_swap_apply_left x a b] at h3
      exact h3 (inOpenArc_rotate.1 h)
  · exact h'

/-- Second rectangle to the right of the first, sharing its lower side and shorter: cutting the
L-shaped domain horizontally gives two empty rectangles. -/
theorem EmptyAt.flip_right_left_of_inOpenArc (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) b p)
    (hsub : InOpenArc (x a) (x b) (x p)) :
    EmptyAt x a p ∧ EmptyAt (x * Equiv.swap a p) a b := by
  have S' : InOpenArc b a p := h1.col_of_right_left hab hpa hpb h2
  have T' : InOpenArc a p b := inOpenArc_rotate.1 S'
  unfold EmptyAt at h2
  rw [mul_swap_apply_right x a b, mul_swap_apply_of_ne x hpa hpb] at h2
  refine ⟨?_, ?_⟩
  · intro i hi hj
    have hj' : InOpenArc (x a) (x b) (x i) := hsub.mono_left hj
    rcases (T'.split i).1 hi with h | h | h
    · exact h1 i h hj'
    · exact hsub.not_swap (h ▸ hj)
    · refine h2 i h ?_
      rw [mul_swap_apply_of_ne x hi.ne_left h.ne_left]
      exact hj
  · unfold EmptyAt
    rw [mul_swap_apply_left x a p, mul_swap_apply_of_ne x hab.symm hpb.symm]
    intro i hi hj
    have hip : i ≠ p := fun hh => S'.asymm (hh ▸ hi)
    rw [mul_swap_apply_of_ne x hi.ne_left hip] at hj
    exact h1 i hi (hsub.mono_right hj)

/-- Second rectangle to the right of the first, sharing its lower side and taller: cutting the
L-shaped domain horizontally gives two empty rectangles. -/
theorem EmptyAt.flip_right_left_of_not_inOpenArc (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) b p)
    (hsub : ¬ InOpenArc (x a) (x b) (x p)) :
    EmptyAt x b p ∧ EmptyAt (x * Equiv.swap b p) a p := by
  have hc : x a ≠ x b := fun h => hab (x.injective h)
  have hqa : x p ≠ x a := fun h => hpa (x.injective h)
  have hqb : x p ≠ x b := fun h => hpb (x.injective h)
  have S' : InOpenArc b a p := h1.col_of_right_left hab hpa hpb h2
  have T' : InOpenArc a p b := inOpenArc_rotate.1 S'
  have hsub' : InOpenArc (x a) (x p) (x b) :=
    inOpenArc_rotate.1 ((inOpenArc_total hc hqa hqb).resolve_left hsub)
  unfold EmptyAt at h2
  rw [mul_swap_apply_right x a b, mul_swap_apply_of_ne x hpa hpb] at h2
  refine ⟨?_, ?_⟩
  · intro i hi hj
    have hia : i ≠ a := fun hh => S'.not_swap (hh ▸ hi)
    refine h2 i hi ?_
    rw [mul_swap_apply_of_ne x hia hi.ne_left]
    exact hsub'.mono_right hj
  · unfold EmptyAt
    rw [mul_swap_apply_of_ne x hab hpa.symm, mul_swap_apply_right x b p]
    intro i hi hj
    rcases (T'.split i).1 hi with h | h | h
    · rw [mul_swap_apply_of_ne x h.ne_right hi.ne_right] at hj
      exact h1 i h hj
    · rw [h, mul_swap_apply_left] at hj
      exact hsub hj
    · rw [mul_swap_apply_of_ne x h.ne_left h.ne_right] at hj
      refine h2 i h ?_
      rw [mul_swap_apply_of_ne x hi.ne_left h.ne_left]
      exact hsub'.mono_left hj

end RightLeft

/-! ### The second rectangle ends at the upper left corner of the first -/

section LeftRight

variable {x : Equiv.Perm (Fin n)} {a b p : Fin n}

/-- If the second rectangle lies to the left of the first, sharing its upper side, the column of
its lower left corner is not between the columns of the first rectangle. -/
theorem EmptyAt.col_of_left_right (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) p a) :
    InOpenArc b a p := by
  have hc : x a ≠ x b := fun h => hab (x.injective h)
  have hqa : x p ≠ x a := fun h => hpa (x.injective h)
  have hqb : x p ≠ x b := fun h => hpb (x.injective h)
  rcases inOpenArc_total hab hpa hpb with h' | h'
  · exfalso
    rcases inOpenArc_total hc hqa hqb with h | h
    · exact h1 p h' h
    · have h3 := h2 b (inOpenArc_rotate.1 (inOpenArc_rotate.1 h'))
      rw [mul_swap_apply_of_ne x hpa hpb, mul_swap_apply_left x a b,
        mul_swap_apply_right x a b] at h3
      exact h3 (inOpenArc_rotate.1 (inOpenArc_rotate.1 h))
  · exact h'

/-- Second rectangle to the left of the first, sharing its upper side and shorter: cutting the
L-shaped domain horizontally gives two empty rectangles. -/
theorem EmptyAt.flip_left_right_of_inOpenArc (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) p a)
    (hsub : InOpenArc (x a) (x b) (x p)) :
    EmptyAt x p b ∧ EmptyAt (x * Equiv.swap p b) a b := by
  have S' : InOpenArc b a p := h1.col_of_left_right hab hpa hpb h2
  have T' : InOpenArc p b a := inOpenArc_rotate.1 (inOpenArc_rotate.1 S')
  unfold EmptyAt at h2
  rw [mul_swap_apply_of_ne x hpa hpb, mul_swap_apply_left x a b] at h2
  refine ⟨?_, ?_⟩
  · intro i hi hj
    have hj' : InOpenArc (x a) (x b) (x i) := hsub.mono_right hj
    rcases (T'.split i).1 hi with h | h | h
    · refine h2 i h ?_
      rw [mul_swap_apply_of_ne x h.ne_right hi.ne_right]
      exact hj
    · exact hsub.not_swap' (h ▸ hj)
    · exact h1 i h hj'
  · unfold EmptyAt
    rw [mul_swap_apply_of_ne x hpa.symm hab, mul_swap_apply_right x p b]
    intro i hi hj
    have hip : i ≠ p := fun hh => S'.asymm (hh ▸ hi)
    rw [mul_swap_apply_of_ne x hip hi.ne_right] at hj
    exact h1 i hi (hsub.mono_left hj)

/-- Second rectangle to the left of the first, sharing its upper side and taller: cutting the
L-shaped domain horizontally gives two empty rectangles. -/
theorem EmptyAt.flip_left_right_of_not_inOpenArc (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) p a)
    (hsub : ¬ InOpenArc (x a) (x b) (x p)) :
    EmptyAt x p a ∧ EmptyAt (x * Equiv.swap p a) p b := by
  have hc : x a ≠ x b := fun h => hab (x.injective h)
  have hqa : x p ≠ x a := fun h => hpa (x.injective h)
  have hqb : x p ≠ x b := fun h => hpb (x.injective h)
  have S' : InOpenArc b a p := h1.col_of_left_right hab hpa hpb h2
  have T' : InOpenArc p b a := inOpenArc_rotate.1 (inOpenArc_rotate.1 S')
  have hsub' : InOpenArc (x p) (x b) (x a) :=
    inOpenArc_rotate.1 (inOpenArc_rotate.1 ((inOpenArc_total hc hqa hqb).resolve_left hsub))
  unfold EmptyAt at h2
  rw [mul_swap_apply_of_ne x hpa hpb, mul_swap_apply_left x a b] at h2
  refine ⟨?_, ?_⟩
  · intro i hi hj
    have hib : i ≠ b := fun hh => T'.not_swap (hh ▸ hi)
    refine h2 i hi ?_
    rw [mul_swap_apply_of_ne x hi.ne_right hib]
    exact hsub'.mono_left hj
  · unfold EmptyAt
    rw [mul_swap_apply_left x p a, mul_swap_apply_of_ne x hpb.symm hab.symm]
    intro i hi hj
    rcases (T'.split i).1 hi with h | h | h
    · rw [mul_swap_apply_of_ne x h.ne_left h.ne_right] at hj
      refine h2 i h ?_
      rw [mul_swap_apply_of_ne x h.ne_right hi.ne_right]
      exact hsub'.mono_right hj
    · rw [h, mul_swap_apply_right] at hj
      exact hsub hj
    · have hip : i ≠ p := fun hh => S'.asymm (hh ▸ h)
      rw [mul_swap_apply_of_ne x hip h.ne_left] at hj
      exact h1 i h hj

end LeftRight

/-! ### Two rectangles without a common column -/

section Disjoint

variable {x : Equiv.Perm (Fin n)} {a b a' b' : Fin n}

/-- Two juxtaposed empty rectangles whose four sides lie on four different vertical circles can be
taken in the other order: both are again empty. -/
theorem EmptyAt.flip_disjoint (hab : a ≠ b) (hab' : a' ≠ b') (haa : a' ≠ a) (hab₂ : a' ≠ b)
    (hba : b' ≠ a) (hbb : b' ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) a' b') :
    EmptyAt x a' b' ∧ EmptyAt (x * Equiv.swap a' b') a b := by
  have hc : x a ≠ x b := fun h => hab (x.injective h)
  have hc' : x a' ≠ x b' := fun h => hab' (x.injective h)
  have hcaa : x a' ≠ x a := fun h => haa (x.injective h)
  have hcab : x a' ≠ x b := fun h => hab₂ (x.injective h)
  have hcba : x b' ≠ x a := fun h => hba (x.injective h)
  have hcbb : x b' ≠ x b := fun h => hbb (x.injective h)
  unfold EmptyAt at h2
  rw [mul_swap_apply_of_ne x haa hab₂, mul_swap_apply_of_ne x hba hbb] at h2
  have K1 := h1 a'
  have K2 := h1 b'
  have K3 := h2 a
  rw [mul_swap_apply_left] at K3
  have K4 := h2 b
  rw [mul_swap_apply_right] at K4
  refine ⟨?_, ?_⟩
  · intro i hi hj
    by_cases hia : i = a
    · rw [hia] at hi hj
      rcases hj.left_of_four hc hcab.symm hcbb.symm with hD2 | hD1
      · exact K3 hi hD2
      · rcases hi.left_of_four hab hab₂.symm hbb.symm with hB2 | hB1
        · exact K4 hB2 hj
        · exact K2 hB1 hD1
    by_cases hib : i = b
    · rw [hib] at hi hj
      rcases hj.right_of_four hc hcaa.symm hcba.symm with hC2 | hC1
      · exact K4 hi hC2
      · rcases hi.right_of_four hab haa.symm hba.symm with hA2 | hA1
        · exact K3 hA2 hj
        · exact K1 hA1 hC1
    · refine h2 i hi ?_
      rw [mul_swap_apply_of_ne x hia hib]
      exact hj
  · unfold EmptyAt
    rw [mul_swap_apply_of_ne x haa.symm hba.symm, mul_swap_apply_of_ne x hab₂.symm hbb.symm]
    intro i hi hj
    by_cases hia : i = a'
    · rw [hia] at hi
      rw [hia, mul_swap_apply_left] at hj
      rcases hi.left_of_four hab' hba hbb with hB1 | hB2
      · exact K2 hB1 hj
      · rcases hj.right_of_four hc' hcaa hcab with hC1 | hC2
        · exact K1 hi hC1
        · exact K4 hB2 hC2
    by_cases hib : i = b'
    · rw [hib] at hi
      rw [hib, mul_swap_apply_right] at hj
      rcases hi.right_of_four hab' haa hab₂ with hA1 | hA2
      · exact K1 hA1 hj
      · rcases hj.left_of_four hc' hcba hcbb with hD1 | hD2
        · exact K2 hi hD1
        · exact K3 hA2 hD2
    · rw [mul_swap_apply_of_ne x hia hib] at hj
      exact h1 i hi hj

end Disjoint

/-! ### The other decomposition of a juxtaposition -/

/-- Moving a transposition across another one, to the left. -/
theorem swap_mul_swap_eq_mul_conj (a b u v : Fin n) :
    Equiv.swap a b * Equiv.swap u v =
      Equiv.swap u v * Equiv.swap (Equiv.swap u v a) (Equiv.swap u v b) := by
  rw [Equiv.swap_mul_eq_mul_swap, Equiv.swap_inv]

/-- Moving a transposition across another one, to the right. -/
theorem swap_mul_swap_eq_conj_mul (a b u v : Fin n) :
    Equiv.swap a b * Equiv.swap u v =
      Equiv.swap (Equiv.swap a b u) (Equiv.swap a b v) * Equiv.swap a b :=
  Equiv.mul_swap_eq_swap_mul _ _ _

/-- The 2-chain of the rectangle that starts at the state `x` and has its left side on the
vertical circle `a` and its right side on `b`, evaluated at the cell `(i, j)`. -/
def colChain (x : Equiv.Perm (Fin n)) (a b i j : Fin n) : ℤ :=
  arcInd a b i * arcInd (x a) (x b) j

/-- The other way of cutting the juxtaposition of two rectangles into two rectangles, by columns.
The first rectangle starts at `x` with sides on `a₁`, `b₁`; the second starts where the first
ends, with sides on `a₂`, `b₂`. The result lists the sides of the two new rectangles. If the
juxtaposition returns to `x` (the two rectangles have the same two columns) nothing is changed.
If the rectangles have no common column they are exchanged. Otherwise they share one column and
one corner, and the L-shaped domain is cut along the other line through its reflex corner. -/
def flipCols (x : Equiv.Perm (Fin n)) (a₁ b₁ a₂ b₂ : Fin n) : Fin n × Fin n × Fin n × Fin n :=
  if a₂ = a₁ then
    if b₂ = b₁ then (a₁, b₁, a₂, b₂)
    else if InOpenArc a₁ b₁ b₂ then (a₁, b₂, b₂, b₁) else (b₁, b₂, a₁, b₁)
  else if b₂ = b₁ then
    if InOpenArc a₁ b₁ a₂ then (a₂, b₁, a₁, a₂) else (a₂, a₁, a₁, b₁)
  else if a₂ = b₁ then
    if b₂ = a₁ then (a₁, b₁, a₂, b₂)
    else if InOpenArc (x a₁) (x b₁) (x b₂) then (a₁, b₂, a₁, b₁) else (b₁, b₂, a₁, b₂)
  else if b₂ = a₁ then
    if InOpenArc (x a₁) (x b₁) (x a₂) then (a₂, b₁, a₁, b₁) else (a₂, a₁, a₂, b₁)
  else (a₂, b₂, a₁, b₁)

/-- `IsFlip x a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂'`: the rectangles with sides on `a₁', b₁'` (from `x`) and
`a₂', b₂'` (from where the former ends) are empty, their juxtaposition ends at the same state and
has the same 2-chain as that of the rectangles with sides on `a₁, b₁` and `a₂, b₂`, the two
intermediate states differ, and `flipCols` sends the primed pair back to the other one. -/
def IsFlip (x : Equiv.Perm (Fin n)) (a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' : Fin n) : Prop :=
  a₁' ≠ b₁' ∧ a₂' ≠ b₂' ∧ EmptyAt x a₁' b₁' ∧ EmptyAt (x * Equiv.swap a₁' b₁') a₂' b₂' ∧
  x * Equiv.swap a₁' b₁' * Equiv.swap a₂' b₂' = x * Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂ ∧
  (∀ i j, colChain x a₁' b₁' i j + colChain (x * Equiv.swap a₁' b₁') a₂' b₂' i j =
    colChain x a₁ b₁ i j + colChain (x * Equiv.swap a₁ b₁) a₂ b₂ i j) ∧
  x * Equiv.swap a₁' b₁' ≠ x * Equiv.swap a₁ b₁ ∧
  flipCols x a₁' b₁' a₂' b₂' = (a₁, b₁, a₂, b₂)

section IsFlip

variable {x : Equiv.Perm (Fin n)} {a b p : Fin n}

/-- The flip of a pair whose second rectangle sits on top of the first, sharing its left side and
narrower. -/
theorem isFlip_left_left_of_inOpenArc (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) a p) (hsub : InOpenArc a b p) :
    IsFlip x a b a p a p p b := by
  have S' : InOpenArc (x a) (x p) (x b) :=
    inOpenArc_rotate.1 (h1.row_of_left_left hab hpa hpb h2)
  obtain ⟨e1, e2⟩ := h1.flip_left_left_of_inOpenArc hab hpa hpb h2 hsub
  refine ⟨hpa.symm, hpb, e1, e2, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, mul_assoc, swap_mul_swap_eq_mul_conj a b a p, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hab.symm hpb.symm]
  · intro i j
    unfold colChain
    rw [mul_swap_apply_right x a p, mul_swap_apply_of_ne x hab.symm hpb.symm,
      mul_swap_apply_left x a b, mul_swap_apply_of_ne x hpa hpb,
      hsub.arcInd_split i, S'.arcInd_split j]
    ring
  · intro e
    have := DFunLike.congr_fun e a
    rw [mul_swap_apply_left, mul_swap_apply_left] at this
    exact hpb (x.injective this)
  · simp [flipCols, hpa, hpb.symm, hab.symm, S']

/-- The flip of a pair whose second rectangle sits on top of the first, sharing its left side and
wider. -/
theorem isFlip_left_left_of_not_inOpenArc (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) a p) (hsub : ¬ InOpenArc a b p) :
    IsFlip x a b a p b p a b := by
  have S : InOpenArc (x b) (x a) (x p) := h1.row_of_left_left hab hpa hpb h2
  have S' : InOpenArc (x a) (x p) (x b) := inOpenArc_rotate.1 S
  have hsub' : InOpenArc a p b :=
    inOpenArc_rotate.1 ((inOpenArc_total hab hpa hpb).resolve_left hsub)
  obtain ⟨e1, e2⟩ := h1.flip_left_left_of_not_inOpenArc hab hpa hpb h2 hsub
  refine ⟨hpb.symm, hab, e1, e2, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, mul_assoc, swap_mul_swap_eq_conj_mul a b a p, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hpa hpb]
  · intro i j
    unfold colChain
    rw [mul_swap_apply_of_ne x hab hpa.symm, mul_swap_apply_left x b p,
      mul_swap_apply_left x a b, mul_swap_apply_of_ne x hpa hpb,
      hsub'.arcInd_split i, S'.arcInd_split j]
    ring
  · intro e
    have := DFunLike.congr_fun e b
    rw [mul_swap_apply_left, mul_swap_apply_right] at this
    exact hpa (x.injective this)
  · simp [flipCols, hab, hpa.symm, hpb.symm, S.not_swap]

/-- The flip of a pair whose second rectangle hangs below the first, sharing its right side and
narrower. -/
theorem isFlip_right_right_of_inOpenArc (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) p b) (hsub : InOpenArc a b p) :
    IsFlip x a b p b p b a p := by
  have T : InOpenArc (x p) (x b) (x a) :=
    inOpenArc_rotate.1 (inOpenArc_rotate.1 (h1.row_of_right_right hab hpa hpb h2))
  obtain ⟨e1, e2⟩ := h1.flip_right_right_of_inOpenArc hab hpa hpb h2 hsub
  refine ⟨hpb, hpa.symm, e1, e2, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, mul_assoc, swap_mul_swap_eq_mul_conj a b p b,
      Equiv.swap_apply_of_ne_of_ne hpa.symm hab, Equiv.swap_apply_right]
  · intro i j
    unfold colChain
    rw [mul_swap_apply_of_ne x hpa.symm hab, mul_swap_apply_left x p b,
      mul_swap_apply_of_ne x hpa hpb, mul_swap_apply_right x a b,
      hsub.arcInd_split i, T.arcInd_split j]
    ring
  · intro e
    have := DFunLike.congr_fun e b
    rw [mul_swap_apply_right, mul_swap_apply_right] at this
    exact hpa (x.injective this)
  · simp [flipCols, hpa.symm, hpb, hab, T]

/-- The flip of a pair whose second rectangle hangs below the first, sharing its right side and
wider. -/
theorem isFlip_right_right_of_not_inOpenArc (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) p b) (hsub : ¬ InOpenArc a b p) :
    IsFlip x a b p b p a a b := by
  have T : InOpenArc (x p) (x b) (x a) :=
    inOpenArc_rotate.1 (inOpenArc_rotate.1 (h1.row_of_right_right hab hpa hpb h2))
  have hsub' : InOpenArc p b a :=
    inOpenArc_rotate.1 (inOpenArc_rotate.1 ((inOpenArc_total hab hpa hpb).resolve_left hsub))
  obtain ⟨e1, e2⟩ := h1.flip_right_right_of_not_inOpenArc hab hpa hpb h2 hsub
  refine ⟨hpa, hab, e1, e2, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, mul_assoc, swap_mul_swap_eq_conj_mul a b p b,
      Equiv.swap_apply_of_ne_of_ne hpa hpb, Equiv.swap_apply_right]
  · intro i j
    unfold colChain
    rw [mul_swap_apply_right x p a, mul_swap_apply_of_ne x hpb.symm hab.symm,
      mul_swap_apply_of_ne x hpa hpb, mul_swap_apply_right x a b,
      hsub'.arcInd_split i, T.arcInd_split j]
    ring
  · intro e
    have := DFunLike.congr_fun e a
    rw [mul_swap_apply_right, mul_swap_apply_left] at this
    exact hpb (x.injective this)
  · simp [flipCols, hpa.symm, hab.symm, hpb.symm, T.not_swap]

/-- The flip of a pair whose second rectangle lies to the right of the first, sharing its lower
side and shorter. -/
theorem isFlip_right_left_of_inOpenArc (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) b p)
    (hsub : InOpenArc (x a) (x b) (x p)) :
    IsFlip x a b b p a p a b := by
  have S' : InOpenArc b a p := h1.col_of_right_left hab hpa hpb h2
  have T' : InOpenArc a p b := inOpenArc_rotate.1 S'
  obtain ⟨e1, e2⟩ := h1.flip_right_left_of_inOpenArc hab hpa hpb h2 hsub
  refine ⟨hpa.symm, hab, e1, e2, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, mul_assoc, swap_mul_swap_eq_conj_mul a b b p, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hpa hpb]
  · intro i j
    unfold colChain
    rw [mul_swap_apply_left x a p, mul_swap_apply_of_ne x hab.symm hpb.symm,
      mul_swap_apply_right x a b, mul_swap_apply_of_ne x hpa hpb,
      T'.arcInd_split i, hsub.arcInd_split j]
    ring
  · intro e
    have := DFunLike.congr_fun e a
    rw [mul_swap_apply_left, mul_swap_apply_left] at this
    exact hpb (x.injective this)
  · simp [flipCols, hpb.symm, T']

/-- The flip of a pair whose second rectangle lies to the right of the first, sharing its lower
side and taller. -/
theorem isFlip_right_left_of_not_inOpenArc (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) b p)
    (hsub : ¬ InOpenArc (x a) (x b) (x p)) :
    IsFlip x a b b p b p a p := by
  have hc : x a ≠ x b := fun h => hab (x.injective h)
  have hqa : x p ≠ x a := fun h => hpa (x.injective h)
  have hqb : x p ≠ x b := fun h => hpb (x.injective h)
  have S' : InOpenArc b a p := h1.col_of_right_left hab hpa hpb h2
  have T' : InOpenArc a p b := inOpenArc_rotate.1 S'
  have hsub' : InOpenArc (x a) (x p) (x b) :=
    inOpenArc_rotate.1 ((inOpenArc_total hc hqa hqb).resolve_left hsub)
  obtain ⟨e1, e2⟩ := h1.flip_right_left_of_not_inOpenArc hab hpa hpb h2 hsub
  refine ⟨hpb.symm, hpa.symm, e1, e2, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, mul_assoc, swap_mul_swap_eq_mul_conj a b b p,
      Equiv.swap_apply_of_ne_of_ne hab hpa.symm, Equiv.swap_apply_left]
  · intro i j
    unfold colChain
    rw [mul_swap_apply_of_ne x hab hpa.symm, mul_swap_apply_right x b p,
      mul_swap_apply_right x a b, mul_swap_apply_of_ne x hpa hpb,
      T'.arcInd_split i, hsub'.arcInd_split j]
    ring
  · intro e
    have := DFunLike.congr_fun e b
    rw [mul_swap_apply_left, mul_swap_apply_right] at this
    exact hpa (x.injective this)
  · simp [flipCols, hab, S'.not_swap]

/-- The flip of a pair whose second rectangle lies to the left of the first, sharing its upper
side and shorter. -/
theorem isFlip_left_right_of_inOpenArc (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) p a)
    (hsub : InOpenArc (x a) (x b) (x p)) :
    IsFlip x a b p a p b a b := by
  have S' : InOpenArc b a p := h1.col_of_left_right hab hpa hpb h2
  have T' : InOpenArc p b a := inOpenArc_rotate.1 (inOpenArc_rotate.1 S')
  obtain ⟨e1, e2⟩ := h1.flip_left_right_of_inOpenArc hab hpa hpb h2 hsub
  refine ⟨hpb, hab, e1, e2, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, mul_assoc, swap_mul_swap_eq_conj_mul a b p a,
      Equiv.swap_apply_of_ne_of_ne hpa hpb, Equiv.swap_apply_left]
  · intro i j
    unfold colChain
    rw [mul_swap_apply_of_ne x hpa.symm hab, mul_swap_apply_right x p b,
      mul_swap_apply_of_ne x hpa hpb, mul_swap_apply_left x a b,
      T'.arcInd_split i, hsub.arcInd_split j]
    ring
  · intro e
    have := DFunLike.congr_fun e b
    rw [mul_swap_apply_right, mul_swap_apply_right] at this
    exact hpa (x.injective this)
  · simp [flipCols, hpa.symm, T']

/-- The flip of a pair whose second rectangle lies to the left of the first, sharing its upper
side and taller. -/
theorem isFlip_left_right_of_not_inOpenArc (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) p a)
    (hsub : ¬ InOpenArc (x a) (x b) (x p)) :
    IsFlip x a b p a p a p b := by
  have hc : x a ≠ x b := fun h => hab (x.injective h)
  have hqa : x p ≠ x a := fun h => hpa (x.injective h)
  have hqb : x p ≠ x b := fun h => hpb (x.injective h)
  have S' : InOpenArc b a p := h1.col_of_left_right hab hpa hpb h2
  have T' : InOpenArc p b a := inOpenArc_rotate.1 (inOpenArc_rotate.1 S')
  have hsub' : InOpenArc (x p) (x b) (x a) :=
    inOpenArc_rotate.1 (inOpenArc_rotate.1 ((inOpenArc_total hc hqa hqb).resolve_left hsub))
  obtain ⟨e1, e2⟩ := h1.flip_left_right_of_not_inOpenArc hab hpa hpb h2 hsub
  refine ⟨hpa, hpb, e1, e2, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, mul_assoc, swap_mul_swap_eq_mul_conj a b p a, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hpb.symm hab.symm]
  · intro i j
    unfold colChain
    rw [mul_swap_apply_left x p a, mul_swap_apply_of_ne x hpb.symm hab.symm,
      mul_swap_apply_of_ne x hpa hpb, mul_swap_apply_left x a b,
      T'.arcInd_split i, hsub'.arcInd_split j]
    ring
  · intro e
    have := DFunLike.congr_fun e a
    rw [mul_swap_apply_right, mul_swap_apply_left] at this
    exact hpb (x.injective this)
  · simp [flipCols, hab.symm, T'.not_swap]

/-- The flip of a pair of rectangles without a common column. -/
theorem isFlip_disjoint {a' b' : Fin n} (hab : a ≠ b) (hab' : a' ≠ b') (haa : a' ≠ a)
    (hab₂ : a' ≠ b) (hba : b' ≠ a) (hbb : b' ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * Equiv.swap a b) a' b') :
    IsFlip x a b a' b' a' b' a b := by
  obtain ⟨e1, e2⟩ := h1.flip_disjoint hab hab' haa hab₂ hba hbb h2
  refine ⟨hab', hab, e1, e2, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, mul_assoc, swap_mul_swap_eq_mul_conj a b a' b',
      Equiv.swap_apply_of_ne_of_ne haa.symm hba.symm,
      Equiv.swap_apply_of_ne_of_ne hab₂.symm hbb.symm]
  · intro i j
    unfold colChain
    rw [mul_swap_apply_of_ne x haa.symm hba.symm, mul_swap_apply_of_ne x hab₂.symm hbb.symm,
      mul_swap_apply_of_ne x haa hab₂, mul_swap_apply_of_ne x hba hbb]
    ring
  · intro e
    have := DFunLike.congr_fun e a'
    rw [mul_swap_apply_left, mul_swap_apply_of_ne x haa hab₂] at this
    exact hab' (x.injective this).symm
  · simp [flipCols, haa.symm, hab₂.symm, hba.symm, hbb.symm]

end IsFlip

section FlipCols

variable {x : Equiv.Perm (Fin n)} {a₁ b₁ a₂ b₂ : Fin n}

/-- `flipCols` on a pair of empty rectangles whose juxtaposition does not return to the initial
state: the result is again a pair of empty rectangles with the same juxtaposition (same final
state, same 2-chain) and a different intermediate state, and `flipCols` sends it back. -/
theorem isFlip_flipCols (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) (e₁ : EmptyAt x a₁ b₁)
    (e₂ : EmptyAt (x * Equiv.swap a₁ b₁) a₂ b₂) (hv : ¬ (a₂ = a₁ ∧ b₂ = b₁))
    (hh : ¬ (a₂ = b₁ ∧ b₂ = a₁)) :
    IsFlip x a₁ b₁ a₂ b₂ (flipCols x a₁ b₁ a₂ b₂).1 (flipCols x a₁ b₁ a₂ b₂).2.1
      (flipCols x a₁ b₁ a₂ b₂).2.2.1 (flipCols x a₁ b₁ a₂ b₂).2.2.2 := by
  by_cases c1 : a₂ = a₁
  · have hb : b₂ ≠ b₁ := fun h => hv ⟨c1, h⟩
    rw [c1] at e₂ h₂ ⊢
    by_cases c3 : InOpenArc a₁ b₁ b₂
    · rw [show flipCols x a₁ b₁ a₁ b₂ = (a₁, b₂, b₂, b₁) by simp [flipCols, hb, c3]]
      exact isFlip_left_left_of_inOpenArc h₁ h₂.symm hb e₁ e₂ c3
    · rw [show flipCols x a₁ b₁ a₁ b₂ = (b₁, b₂, a₁, b₁) by simp [flipCols, hb, c3]]
      exact isFlip_left_left_of_not_inOpenArc h₁ h₂.symm hb e₁ e₂ c3
  by_cases c2 : b₂ = b₁
  · rw [c2] at e₂ h₂ ⊢
    by_cases c3 : InOpenArc a₁ b₁ a₂
    · rw [show flipCols x a₁ b₁ a₂ b₁ = (a₂, b₁, a₁, a₂) by simp [flipCols, c1, c3]]
      exact isFlip_right_right_of_inOpenArc h₁ c1 h₂ e₁ e₂ c3
    · rw [show flipCols x a₁ b₁ a₂ b₁ = (a₂, a₁, a₁, b₁) by simp [flipCols, c1, c3]]
      exact isFlip_right_right_of_not_inOpenArc h₁ c1 h₂ e₁ e₂ c3
  by_cases c4 : a₂ = b₁
  · have hb : b₂ ≠ a₁ := fun h => hh ⟨c4, h⟩
    rw [c4] at e₂ h₂ ⊢
    by_cases c5 : InOpenArc (x a₁) (x b₁) (x b₂)
    · rw [show flipCols x a₁ b₁ b₁ b₂ = (a₁, b₂, a₁, b₁) by
        simp [flipCols, h₁.symm, c2, hb, c5]]
      exact isFlip_right_left_of_inOpenArc h₁ hb c2 e₁ e₂ c5
    · rw [show flipCols x a₁ b₁ b₁ b₂ = (b₁, b₂, a₁, b₂) by
        simp [flipCols, h₁.symm, c2, hb, c5]]
      exact isFlip_right_left_of_not_inOpenArc h₁ hb c2 e₁ e₂ c5
  by_cases c6 : b₂ = a₁
  · rw [c6] at e₂ h₂ ⊢
    by_cases c7 : InOpenArc (x a₁) (x b₁) (x a₂)
    · rw [show flipCols x a₁ b₁ a₂ a₁ = (a₂, b₁, a₁, b₁) by
        simp [flipCols, c1, h₁, c4, c7]]
      exact isFlip_left_right_of_inOpenArc h₁ c1 c4 e₁ e₂ c7
    · rw [show flipCols x a₁ b₁ a₂ a₁ = (a₂, a₁, a₂, b₁) by
        simp [flipCols, c1, h₁, c4, c7]]
      exact isFlip_left_right_of_not_inOpenArc h₁ c1 c4 e₁ e₂ c7
  · rw [show flipCols x a₁ b₁ a₂ b₂ = (a₂, b₂, a₁, b₁) by simp [flipCols, c1, c2, c4, c6]]
    exact isFlip_disjoint h₁ h₂ c1 c4 c6 c2 e₁ e₂

end FlipCols

/-! ### Juxtapositions that return to the initial state -/

section Annulus

variable {x : Equiv.Perm (Fin n)} {a b : Fin n}

/-- A rectangle with no vertical circle strictly between its sides is empty. -/
theorem emptyAt_of_forall_not_col (x : Equiv.Perm (Fin n)) (h : ∀ i, ¬ InOpenArc a b i) :
    EmptyAt x a b :=
  fun i hi _ => h i hi

/-- A rectangle with no horizontal circle strictly between its sides is empty. -/
theorem emptyAt_of_forall_not_row (h : ∀ j, ¬ InOpenArc (x a) (x b) j) : EmptyAt x a b :=
  fun i _ hj => h (x i) hj

/-- The juxtaposition of two rectangles returns to the initial state exactly when the second one
has the same two columns as the first. -/
theorem mul_swap_mul_swap_eq_self_iff {a₂ b₂ : Fin n} (hab : a ≠ b) (hab₂ : a₂ ≠ b₂) :
    x * Equiv.swap a b * Equiv.swap a₂ b₂ = x ↔ (a₂ = a ∧ b₂ = b) ∨ (a₂ = b ∧ b₂ = a) := by
  constructor
  · intro h
    have ha := DFunLike.congr_fun h a₂
    have hb := DFunLike.congr_fun h b₂
    rw [mul_swap_apply_left] at ha
    rw [mul_swap_apply_right] at hb
    have key : ∀ c d : Fin n, c ≠ d → (x * Equiv.swap a b) c = x d → (c = a ∧ d = b) ∨
        (c = b ∧ d = a) := by
      intro c d hcd hc
      by_cases h1 : c = a
      · rw [h1, mul_swap_apply_left] at hc
        exact Or.inl ⟨h1, (x.injective hc).symm⟩
      by_cases h2 : c = b
      · rw [h2, mul_swap_apply_right] at hc
        exact Or.inr ⟨h2, (x.injective hc).symm⟩
      · rw [mul_swap_apply_of_ne x h1 h2] at hc
        exact absurd (x.injective hc) hcd
    rcases key a₂ b₂ hab₂ hb with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    · rw [mul_assoc, Equiv.swap_comm a₂ b₂, Equiv.swap_mul_self, mul_one]

/-- If two empty rectangles with the same left and the same right side are juxtaposed, they fill
a vertical annulus of width one: the right side is the cyclic successor of the left side. -/
theorem EmptyAt.eq_finRotate_of_same (hab : a ≠ b) (h1 : EmptyAt x a b)
    (h2 : EmptyAt (x * Equiv.swap a b) a b) : b = finRotate n a := by
  refine (forall_not_inOpenArc_iff hab).1 fun i hi => ?_
  have hc : x a ≠ x b := fun h => hab (x.injective h)
  have h3 := h2 i hi
  rw [mul_swap_apply_left, mul_swap_apply_right, mul_swap_apply_of_ne x hi.ne_left hi.ne_right]
    at h3
  rcases inOpenArc_total hc (fun h => hi.ne_left (x.injective h))
    (fun h => hi.ne_right (x.injective h)) with h | h
  · exact h1 i hi h
  · exact h3 h

/-- If the second of two juxtaposed empty rectangles has the sides of the first in the other
order, they fill a horizontal annulus of height one: the upper side of the first is the cyclic
successor of its lower side. -/
theorem EmptyAt.apply_eq_finRotate_of_swap (hab : a ≠ b) (h1 : EmptyAt x a b)
    (h2 : EmptyAt (x * Equiv.swap a b) b a) : x b = finRotate n (x a) := by
  have hc : x a ≠ x b := fun h => hab (x.injective h)
  refine (forall_not_inOpenArc_iff hc).1 fun j hj => ?_
  obtain ⟨i, rfl⟩ := x.surjective j
  have hia : i ≠ a := fun h => hj.ne_left (by rw [h])
  have hib : i ≠ b := fun h => hj.ne_right (by rw [h])
  rcases inOpenArc_total hab hia hib with h | h
  · exact h1 i h hj
  · have h3 := h2 i h
    rw [mul_swap_apply_right, mul_swap_apply_left, mul_swap_apply_of_ne x hia hib] at h3
    exact h3 hj

/-- The 2-chain of two juxtaposed rectangles with the same sides is the vertical annulus between
these sides. -/
theorem colChain_add_same (x : Equiv.Perm (Fin n)) (hab : a ≠ b) (i j : Fin n) :
    colChain x a b i j + colChain (x * Equiv.swap a b) a b i j = arcInd a b i := by
  have hc : x a ≠ x b := fun h => hab (x.injective h)
  unfold colChain
  rw [mul_swap_apply_left, mul_swap_apply_right, ← mul_add, arcInd_compl hc, mul_one]

/-- The 2-chain of two juxtaposed rectangles, the second with the sides of the first in the other
order, is the horizontal annulus between the lower and the upper side of the first. -/
theorem colChain_add_swap (x : Equiv.Perm (Fin n)) (hab : a ≠ b) (i j : Fin n) :
    colChain x a b i j + colChain (x * Equiv.swap a b) b a i j = arcInd (x a) (x b) j := by
  unfold colChain
  rw [mul_swap_apply_left, mul_swap_apply_right, ← add_mul, arcInd_compl hab, one_mul]

end Annulus

end Grid
