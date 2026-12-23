/-
Cyclic arcs of `Fin n`: lemmas on `Grid.InArc` and `Grid.InOpenArc`.
-/
import Canon.Grid.Rect
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring

/-!
# Cyclic arcs of `Fin n`

One-dimensional facts about the cyclic intervals `Grid.InArc` (half-open) and `Grid.InOpenArc`
(open) used for the rectangles of a toroidal grid: rotation of the three arguments, trichotomy,
splitting an arc at an inner point, the indicator `Grid.arcInd` of a half-open arc with its
additivity, and arcs without inner points (`finRotate` is the cyclic successor).

All proofs unfold the two definitions into order statements on `Fin n` and call `omega`.
-/

namespace Grid

variable {n : ℕ}

/-! ### Open arcs -/

/-- A point strictly inside the arc from `a` to `b` is not `a`. -/
theorem InOpenArc.ne_left {a b i : Fin n} (h : InOpenArc a b i) : i ≠ a := by
  simp only [InOpenArc] at h; omega

/-- A point strictly inside the arc from `a` to `b` is not `b`. -/
theorem InOpenArc.ne_right {a b i : Fin n} (h : InOpenArc a b i) : i ≠ b := by
  simp only [InOpenArc] at h; omega

/-- An arc with an inner point has two different ends. -/
theorem InOpenArc.ne {a b i : Fin n} (h : InOpenArc a b i) : a ≠ b := by
  simp only [InOpenArc] at h; omega

/-- Cyclic rotation: `p` lies strictly between `a` and `b` exactly when `a` lies strictly between
`b` and `p`. -/
theorem inOpenArc_rotate {a b p : Fin n} : InOpenArc a b p ↔ InOpenArc b p a := by
  simp only [InOpenArc]; omega

/-- Three different points: the third lies on one of the two open arcs cut out by the others. -/
theorem inOpenArc_total {a b p : Fin n} (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b) :
    InOpenArc a b p ∨ InOpenArc b a p := by
  simp only [InOpenArc]; omega

/-- The two open arcs between `a` and `b` are disjoint. -/
theorem InOpenArc.asymm {a b p : Fin n} (h : InOpenArc a b p) : ¬ InOpenArc b a p := by
  simp only [InOpenArc] at *; omega

/-- If `p` lies strictly between `a` and `b`, then `b` does not lie strictly between `a` and
`p`. -/
theorem InOpenArc.not_swap {a b p : Fin n} (h : InOpenArc a b p) : ¬ InOpenArc a p b := by
  simp only [InOpenArc] at *; omega

/-- If `p` lies strictly between `a` and `b`, then `a` does not lie strictly between `p` and
`b`. -/
theorem InOpenArc.not_swap' {a b p : Fin n} (h : InOpenArc a b p) : ¬ InOpenArc p b a := by
  simp only [InOpenArc] at *; omega

/-- For three different points, the open arc from `b` to `a` is the complement of the open arc
from `a` to `b`. -/
theorem inOpenArc_compl {a b i : Fin n} (hab : a ≠ b) (hia : i ≠ a) (hib : i ≠ b) :
    InOpenArc b a i ↔ ¬ InOpenArc a b i := by
  simp only [InOpenArc]; omega

/-- An open arc splits at an inner point `p` into the open arc before `p`, the point `p` and the
open arc after `p`. -/
theorem InOpenArc.split {a b p : Fin n} (h : InOpenArc a b p) (i : Fin n) :
    InOpenArc a b i ↔ InOpenArc a p i ∨ i = p ∨ InOpenArc p b i := by
  simp only [InOpenArc] at *; omega

/-- The part of an open arc before an inner point lies in the arc. -/
theorem InOpenArc.mono_left {a b p i : Fin n} (h : InOpenArc a b p) (hi : InOpenArc a p i) :
    InOpenArc a b i :=
  (h.split i).2 (Or.inl hi)

/-- The part of an open arc after an inner point lies in the arc. -/
theorem InOpenArc.mono_right {a b p i : Fin n} (h : InOpenArc a b p) (hi : InOpenArc p b i) :
    InOpenArc a b i :=
  (h.split i).2 (Or.inr (Or.inr hi))

/-- Four different points on the circle: if `a'` lies strictly between `a` and `b`, then so does
`b'`, or else `b` lies strictly between `a'` and `b'`. -/
theorem InOpenArc.left_of_four {a b a' b' : Fin n} (h : InOpenArc a b a') (hab' : a' ≠ b')
    (h1 : b' ≠ a) (h2 : b' ≠ b) : InOpenArc a b b' ∨ InOpenArc a' b' b := by
  simp only [InOpenArc] at *; omega

/-- Four different points on the circle: if `b'` lies strictly between `a` and `b`, then so does
`a'`, or else `a` lies strictly between `a'` and `b'`. -/
theorem InOpenArc.right_of_four {a b a' b' : Fin n} (h : InOpenArc a b b') (hab' : a' ≠ b')
    (h1 : a' ≠ a) (h2 : a' ≠ b) : InOpenArc a b a' ∨ InOpenArc a' b' a := by
  simp only [InOpenArc] at *; omega

/-! ### Half-open arcs -/

/-- The initial point of a half-open arc with different ends lies on it. -/
theorem inArc_left {a b : Fin n} (hab : a ≠ b) : InArc a b a := by
  simp only [InArc]; omega

/-- The final point of a half-open arc does not lie on it. -/
theorem not_inArc_right {a b : Fin n} : ¬ InArc a b b := by
  simp only [InArc]; omega

/-- A half-open arc splits at an inner point into two half-open arcs. -/
theorem InOpenArc.inArc_split {a b p : Fin n} (h : InOpenArc a b p) (i : Fin n) :
    InArc a b i ↔ InArc a p i ∨ InArc p b i := by
  simp only [InOpenArc, InArc] at *; omega

/-- The two half-open arcs into which an inner point splits an arc are disjoint. -/
theorem InOpenArc.inArc_disjoint {a b p : Fin n} (h : InOpenArc a b p) (i : Fin n) :
    ¬ (InArc a p i ∧ InArc p b i) := by
  simp only [InOpenArc, InArc] at *; omega

/-- The half-open arc from `b` to `a` is the complement of the half-open arc from `a` to `b`. -/
theorem inArc_compl {a b i : Fin n} (hab : a ≠ b) : InArc b a i ↔ ¬ InArc a b i := by
  simp only [InArc]; omega

/-- Two half-open arcs with the same points, one of them with different ends, have the same
ends. -/
theorem inArc_ext {a b a' b' : Fin n} (hab' : a' ≠ b')
    (h : ∀ i, InArc a b i ↔ InArc a' b' i) : a = a' ∧ b = b' := by
  have h1 := h a
  have h2 := h b
  have h3 := h a'
  have h4 := h b'
  simp only [InArc] at h1 h2 h3 h4
  refine ⟨?_, ?_⟩
  · by_contra hne
    have h5 : InOpenArc a' b' a := by simp only [InOpenArc]; omega
    have h6 : InOpenArc a b a' := by simp only [InOpenArc]; omega
    simp only [InOpenArc] at h5 h6
    omega
  · by_contra hne
    have h5 : InOpenArc a' b' b ∨ InOpenArc a b b' := by simp only [InOpenArc]; omega
    simp only [InOpenArc] at h5
    omega

/-! ### Indicators -/

/-- The indicator of the half-open cyclic arc from `a` to `b`, with integer values. -/
def arcInd (a b i : Fin n) : ℤ := if InArc a b i then 1 else 0

/-- The indicator of an arc is additive when the arc is split at an inner point. -/
theorem InOpenArc.arcInd_split {a b p : Fin n} (h : InOpenArc a b p) (i : Fin n) :
    arcInd a b i = arcInd a p i + arcInd p b i := by
  have h1 := h.inArc_split i
  have h2 := h.inArc_disjoint i
  unfold arcInd
  split_ifs <;> tauto

/-- The indicators of the two half-open arcs between different points add up to `1`. -/
theorem arcInd_compl {a b : Fin n} (hab : a ≠ b) (i : Fin n) :
    arcInd a b i + arcInd b a i = 1 := by
  have h1 := inArc_compl (i := i) hab
  unfold arcInd
  split_ifs <;> tauto

/-- The 2-chain of a rectangle is the product of the indicators of its two arcs. -/
theorem RectB.chain_apply (r : RectB n) (p : Fin n × Fin n) :
    r.chain p = arcInd r.left r.right p.1 * arcInd r.bottom r.top p.2 := by
  unfold RectB.chain arcInd
  split_ifs <;> simp_all

/-! ### Arcs without inner points -/

/-- The value of the cyclic successor `finRotate n`. -/
theorem coe_finRotate_eq (a : Fin n) :
    ((finRotate n a : Fin n) : ℕ) = if (a : ℕ) + 1 = n then 0 else (a : ℕ) + 1 := by
  cases n with
  | zero => exact a.elim0
  | succ m =>
    rw [coe_finRotate]
    have : a = Fin.last m ↔ (a : ℕ) + 1 = m + 1 := by
      rw [Fin.ext_iff, Fin.val_last]; omega
    simp only [this]

/-- The open arc from `a` to `b ≠ a` has no point exactly when `b` is the cyclic successor of
`a`. -/
theorem forall_not_inOpenArc_iff {a b : Fin n} (hab : a ≠ b) :
    (∀ i, ¬ InOpenArc a b i) ↔ b = finRotate n a := by
  have hv := coe_finRotate_eq a
  constructor
  · intro h
    have h1 := h (finRotate n a)
    simp only [InOpenArc] at h1
    split_ifs at hv <;> omega
  · rintro rfl i
    simp only [InOpenArc]
    split_ifs at hv <;> omega

/-- The half-open arc from `a` to its cyclic successor is the point `a`, on a grid with at least
two circles. -/
theorem inArc_finRotate_iff {a i : Fin n} (hn : 2 ≤ n) : InArc a (finRotate n a) i ↔ i = a := by
  have hv := coe_finRotate_eq a
  simp only [InArc]
  split_ifs at hv <;> omega

/-- On a grid with at least two circles the cyclic successor of `a` differs from `a`. -/
theorem finRotate_ne_self {a : Fin n} (hn : 2 ≤ n) : finRotate n a ≠ a := by
  have hv := coe_finRotate_eq a
  split_ifs at hv <;> omega

end Grid
