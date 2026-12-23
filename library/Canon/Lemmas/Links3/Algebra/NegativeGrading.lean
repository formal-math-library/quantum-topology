/-
Algebras graded by the natural numbers, graded by the integers with the opposite sign.
-/
import Mathlib.Algebra.DirectSum.Algebra
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The opposite grading of an algebra graded by the natural numbers

A cochain algebra `⨁ A q`, `q ∈ ℕ`, is a chain algebra with `A q` in degree `-q`.  Here `deg n` is a
family of submodules of `⨁ A q` whose elements are those with no component in a degree other than
`-n`.

* `Published3.NegativeGrading.eq_of`: an element of `deg n` is homogeneous of degree `-n` or zero.
* `Published3.NegativeGrading.gradedAlgebra`: `deg` makes `⨁ A q` a graded algebra.
-/

open scoped DirectSum

namespace Published3.NegativeGrading

variable {R : Type*} [CommRing R] {A : ℕ → Type*} [∀ q, AddCommGroup (A q)] [∀ q, Module R (A q)]
  {deg : ℤ → Submodule R (⨁ q, A q)}

/-- An element of a piece is homogeneous or zero. -/
theorem eq_of (h : ∀ n x, x ∈ deg n ↔ ∀ q : ℕ, (q : ℤ) ≠ -n → x q = 0) {n : ℤ} {x : ⨁ q, A q}
    (hx : x ∈ deg n) : x = 0 ∨ ∃ (q : ℕ) (a : A q), n = -q ∧ x = DirectSum.of A q a := by
  by_cases hn : ∃ q : ℕ, n = -q
  · obtain ⟨q, rfl⟩ := hn
    refine Or.inr ⟨q, x q, rfl, DFinsupp.ext fun r => ?_⟩
    by_cases hr : r = q
    · subst hr
      exact (DirectSum.of_eq_same _ _).symm
    · exact ((h _ x).1 hx r fun e => hr (by simpa using e)).trans
        (DirectSum.of_eq_of_ne _ _ _ hr).symm
  · exact Or.inl (DFinsupp.ext fun r => (h n x).1 hx r fun e => hn ⟨r, by rw [e, neg_neg]⟩)

/-- A homogeneous element lies in its piece. -/
theorem of_mem (h : ∀ n x, x ∈ deg n ↔ ∀ q : ℕ, (q : ℤ) ≠ -n → x q = 0) (q : ℕ) (a : A q) :
    DirectSum.of A q a ∈ deg (-q) :=
  (h _ _).2 fun _ hr => DirectSum.of_eq_of_ne _ _ _ fun e => hr (by rw [e, neg_neg])

/-- The direct sum is the direct sum of the pieces. -/
theorem isInternal (h : ∀ n x, x ∈ deg n ↔ ∀ q : ℕ, (q : ℤ) ≠ -n → x q = 0) :
    DirectSum.IsInternal deg := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) (eq_top_iff.2 ?_)
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    let S : Submodule R (⨁ q, A q) :=
      { carrier := {x | ∀ q : ℕ, (q : ℤ) = -n → x q = 0}
        add_mem' := fun h h' q hq => by rw [DirectSum.add_apply, h q hq, h' q hq, add_zero]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c η h q hq => by rw [DirectSum.smul_apply, h q hq, smul_zero] }
    have hS : ⨆ (j : ℤ) (_ : j ≠ n), deg j ≤ S := iSup₂_le fun j hj y hy q hq =>
      (h j y).1 hy q fun e => hj (neg_injective (e.symm.trans hq))
    refine DFinsupp.ext fun q => ?_
    by_cases hq : (q : ℤ) = -n
    · exact hS hx' q hq
    · exact (h n x).1 hx q hq
  · rintro x -
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | of q a => exact Submodule.mem_iSup_of_mem _ (of_mem h q a)

/-- The pieces make the direct sum a graded algebra. -/
noncomputable abbrev gradedAlgebra [DirectSum.GRing A] [DirectSum.GAlgebra R A]
    (h : ∀ n x, x ∈ deg n ↔ ∀ q : ℕ, (q : ℤ) ≠ -n → x q = 0) : GradedAlgebra deg where
  one_mem := of_mem h 0 GradedMonoid.GOne.one
  mul_mem m n x y hx hy := by
    obtain rfl | ⟨p, a, rfl, rfl⟩ := eq_of h hx
    · rw [zero_mul]
      exact zero_mem _
    obtain rfl | ⟨q, b, rfl, rfl⟩ := eq_of h hy
    · rw [mul_zero]
      exact zero_mem _
    rw [DirectSum.of_mul_of, ← neg_add, ← Nat.cast_add]
    exact of_mem h _ _
  toDecomposition := (isInternal h).chooseDecomposition

end Published3.NegativeGrading
