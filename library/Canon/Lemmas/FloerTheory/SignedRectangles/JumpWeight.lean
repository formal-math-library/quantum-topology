/-
Lemmas only: weights by the difference of the multiplicities at two points.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Weights by a difference of multiplicities

A piece with one multiplicity at each of two points has as weight a power of a unit, the exponent
being the difference of the two.  Where multiplicities add, these weights multiply, and so do
their products over finitely many pairs of points.

## Main definitions

* `FloerTheory.SignedRectangles.jumpWeight`: the weight.
* `FloerTheory.SignedRectangles.multiWeight`: the product over finitely many pairs of points.

## Main results

* `FloerTheory.SignedRectangles.jumpWeight_eq`: its value.
* `FloerTheory.SignedRectangles.jumpWeight_mul`: where multiplicities add the weights multiply.
* `FloerTheory.SignedRectangles.multiWeight_mul`: so do their products.
-/

noncomputable section

namespace FloerTheory.SignedRectangles

variable {R : Type*} [CommRing R] (u : Rˣ) {P Q P' Q' P'' Q'' : ℤ → Prop}

/-- The power of `u` by the difference of the multiplicities read by `P` and `Q`. -/
def jumpWeight (P Q : ℤ → Prop) : R :=
  ↑(u ^ (Classical.epsilon P - Classical.epsilon Q))

/-- The weight of multiplicities `a` and `b`. -/
theorem jumpWeight_eq (hP : ∃! n, P n) (hQ : ∃! n, Q n) {a b : ℤ} (ha : P a) (hb : Q b) :
    jumpWeight u P Q = ↑(u ^ (a - b)) := by
  rw [jumpWeight, hP.unique (Classical.epsilon_spec ⟨a, ha⟩) ha,
    hQ.unique (Classical.epsilon_spec ⟨b, hb⟩) hb]

/-- The weight of pieces glued is the product. -/
theorem jumpWeight_mul (hP : ∃! n, P n) (hQ : ∃! n, Q n) (hP' : ∃! n, P' n) (hQ' : ∃! n, Q' n)
    (hP'' : ∃! n, P'' n) (hQ'' : ∃! n, Q'' n) (hadd : ∀ a b, P a → P' b → P'' (a + b))
    (hadd' : ∀ a b, Q a → Q' b → Q'' (a + b)) :
    jumpWeight u P Q * jumpWeight u P' Q' = jumpWeight u P'' Q'' := by
  obtain ⟨a, ha, -⟩ := id hP
  obtain ⟨b, hb, -⟩ := id hQ
  obtain ⟨a', ha', -⟩ := id hP'
  obtain ⟨b', hb', -⟩ := id hQ'
  rw [jumpWeight_eq u hP hQ ha hb, jumpWeight_eq u hP' hQ' ha' hb',
    jumpWeight_eq u hP'' hQ'' (hadd a a' ha ha') (hadd' b b' hb hb'), ← Units.val_mul, ← zpow_add]
  congr 2
  ring

section Several

variable {ι : Type*} [Fintype ι] (v : ι → Rˣ) {A B A' B' A'' B'' : ι → ℤ → Prop}

/-- The product of the weights read by several pairs. -/
def multiWeight (A B : ι → ℤ → Prop) : R :=
  ∏ a, jumpWeight (v a) (A a) (B a)

/-- The product of the weights is a unit. -/
theorem isUnit_multiWeight (A B : ι → ℤ → Prop) : IsUnit (multiWeight v A B) :=
  IsUnit.prod_univ_iff.2 fun _ => Units.isUnit _

/-- The products of the weights of pieces glued multiply. -/
theorem multiWeight_mul (hA : ∀ a, ∃! n, A a n) (hB : ∀ a, ∃! n, B a n) (hA' : ∀ a, ∃! n, A' a n)
    (hB' : ∀ a, ∃! n, B' a n) (hA'' : ∀ a, ∃! n, A'' a n) (hB'' : ∀ a, ∃! n, B'' a n)
    (hadd : ∀ a k l, A a k → A' a l → A'' a (k + l))
    (hadd' : ∀ a k l, B a k → B' a l → B'' a (k + l)) :
    multiWeight v A B * multiWeight v A' B' = multiWeight v A'' B'' :=
  Finset.prod_mul_distrib.symm.trans (Finset.prod_congr rfl fun a _ =>
    jumpWeight_mul (v a) (hA a) (hB a) (hA' a) (hB' a) (hA'' a) (hB'' a) (hadd a) (hadd' a))

end Several

end FloerTheory.SignedRectangles

end
