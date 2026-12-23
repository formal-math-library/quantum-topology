/-
Sums over the empty rectangles that start at a grid state, as sums over pairs of columns.
-/
import Canon.Lemmas.Grid.EmptyRect
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Sums over the rectangles leaving a grid state

An empty rectangle starting at the grid state `x` is determined by the vertical circles `a ≠ b`
of its left and right sides, and the pair `(a, b)` occurs exactly when no point of `x` lies inside
the rectangle with corners `(a, x a)` and `(b, x b)`.  A sum over the empty rectangles that start
at `x` and satisfy a condition is therefore a double sum over columns.  This is the form in which
the differential of a grid complex is evaluated on a given state.

* `Grid.EmptyRectB.sum_filter_src`: the rewriting of the sum.
* `Grid.colSign`: the value of a sign function on the rectangle from `x` with columns `a`, `b`.
* `Grid.linearCombination_sum_emptyRect_single`: the endomorphism that counts the empty rectangles
  without forbidden markings, on a generator.
-/

namespace Grid

variable {n : ℕ}

/-- A sum over the empty rectangles `r` that start at the state `x` and satisfy `P`, as a double
sum over the columns `a`, `b` of the left and right sides.  The condition `P` and the summand `F`
are given on the rectangle with columns `a`, `b` by `P' a b` and `F' a b`. -/
theorem EmptyRectB.sum_filter_src {M : Type*} [AddCommMonoid M] (x : Equiv.Perm (Fin n))
    (P : EmptyRectB n → Prop) [DecidablePred P] (F : EmptyRectB n → M)
    (P' : Fin n → Fin n → Prop) [DecidableRel P'] (F' : Fin n → Fin n → M)
    (hP : ∀ a b hab h, P (EmptyRectB.ofCols x a b hab h) ↔ P' a b)
    (hF : ∀ a b hab h, F (EmptyRectB.ofCols x a b hab h) = F' a b) :
    ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x ∧ P r), F r =
      ∑ a, ∑ b, if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧ P' a b
        then F' a b else 0 := by
  classical
  rw [← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_bij (fun r _ => (r.rect.left, r.rect.right)) ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨hx, hp⟩ := (Finset.mem_filter.mp hr).2
    subst hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.rect.left_ne_right, r.emptyAt, ?_⟩
    rw [← hP _ _ r.rect.left_ne_right r.emptyAt, EmptyRectB.ofCols_eq]
    exact hp
  · intro r hr r' hr' h
    obtain ⟨hx, -⟩ := (Finset.mem_filter.mp hr).2
    obtain ⟨hx', -⟩ := (Finset.mem_filter.mp hr').2
    simp only [Prod.mk.injEq] at h
    exact EmptyRectB.ext_cols (hx.trans hx'.symm) h.1 h.2
  · rintro ⟨a, b⟩ hab
    obtain ⟨hne, hempty, hp⟩ := (Finset.mem_filter.mp hab).2
    exact ⟨EmptyRectB.ofCols x a b hne hempty,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (hP a b hne hempty).mpr hp⟩, rfl⟩
  · intro r hr
    obtain ⟨hx, -⟩ := (Finset.mem_filter.mp hr).2
    subst hx
    rw [← hF _ _ r.rect.left_ne_right r.emptyAt, EmptyRectB.ofCols_eq]

/-- The value in the ring `k` of the sign function `S` on the empty rectangle that starts at the
state `x` and has its left side on the vertical circle `a` and its right side on `b`; it is `0`
when there is no such empty rectangle. -/
def colSign (k : Type*) [Ring k] (S : EmptyRectB n → ℤˣ) (x : Equiv.Perm (Fin n)) (a b : Fin n) :
    k :=
  if h : a ≠ b ∧ ∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i) then
    (((S (EmptyRectB.ofCols x a b h.1 h.2) : ℤˣ) : ℤ) : k)
  else 0

/-- On an empty rectangle, `Grid.colSign` is the sign of that rectangle. -/
theorem colSign_ofCols (k : Type*) [Ring k] (S : EmptyRectB n → ℤˣ) (x : Equiv.Perm (Fin n))
    (a b : Fin n) (hab : a ≠ b) (h : EmptyAt x a b) :
    colSign k S x a b = (((S (EmptyRectB.ofCols x a b hab h) : ℤˣ) : ℤ) : k) :=
  dif_pos ⟨hab, h⟩

/-- The square of a sign is `1`. -/
theorem colSign_mul_self (k : Type*) [Ring k] (S : EmptyRectB n → ℤˣ) (x : Equiv.Perm (Fin n))
    (a b : Fin n) (hab : a ≠ b) (h : EmptyAt x a b) :
    colSign k S x a b * colSign k S x a b = 1 := by
  rw [colSign_ofCols k S x a b hab h, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

/-- **The rectangle-counting endomorphism on a generator.**  On the free module on the pairs
`(x, m)` of a grid state and an exponent vector, consider the endomorphism sending `(x, m)` to the
sum, over the empty rectangles `r` from `x` that contain no marking of the kind `X` and no marking
of the kind `O` in a column of `Z`, of `S r` times `(r.tgt, m + O(r))`, where `O(r)` counts the
markings `O` in `r`.  Its value on `(x, m)` is a double sum over the columns `a`, `b` of the left
and right sides of the rectangle: the pair `(a, b)` contributes when `a ≠ b`, no point of `x`
lies inside the rectangle with corners `(a, x a)`, `(b, x b)`, and the two conditions on the
markings hold. -/
theorem linearCombination_sum_emptyRect_single (k : Type*) [CommRing k]
    (O X : Equiv.Perm (Fin n)) (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n))
    (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    Finsupp.linearCombination k (fun g : Equiv.Perm (Fin n) × (Fin n → ℕ) =>
        ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n =>
          r.src = g.1 ∧ (∀ i, r.rect.chain (i, X i) = 0) ∧ ∀ i ∈ Z, r.rect.chain (i, O i) = 0),
          Finsupp.single (r.tgt, g.2 + fun i => (r.rect.chain (i, O i)).toNat)
            (((S r : ℤ) : k))) (Finsupp.single (x, m) 1) =
      ∑ a, ∑ b, if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
          ((∀ i, ¬ (InArc a b i ∧ InArc (x a) (x b) (X i))) ∧
            ∀ i ∈ Z, ¬ (InArc a b i ∧ InArc (x a) (x b) (O i)))
        then Finsupp.single (x * Equiv.swap a b,
          m + fun i => if InArc a b i ∧ InArc (x a) (x b) (O i) then 1 else 0)
            (colSign k S x a b)
        else 0 := by
  rw [Finsupp.linearCombination_single, one_smul]
  refine EmptyRectB.sum_filter_src x _ _ _ _ ?_ ?_
  · intro a b hab h
    simp only [EmptyRectB.chain_ofCols]
    simp
  · intro a b hab h
    rw [colSign_ofCols k S x a b hab h]
    congr 2
    funext i
    simp only [EmptyRectB.chain_ofCols, Pi.add_apply]
    split_ifs <;> rfl

end Grid
