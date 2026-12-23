import Canon.Lemmas.BorderedKnot.Euler.Weights
import Canon.Published2.DABimodule.EulerMatrix
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Signed sums of generators and the matrix of a type DA bimodule

The proof that the Euler characteristic of the bordered knot invariant is the Alexander polynomial
adds up `(-1) ^ M t ^ A` over the generators of a bimodule between two given states, with the Maslov
grading `M` and the Alexander grading `A`.  These sums are the entries of the matrix of graded Euler
characteristics of the bimodule.

## Main result

* `Published2.Links.BorderedKnot.pairWeight_eq_eulerMatrix`
-/

namespace Published2.Links.BorderedKnot

open _root_.BorderedKnot

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁)

/-- The sum of the proofs is zero for sets of intervals that are not states of the two lines. -/
theorem pairWeight_eq_zero {y x : Finset ℕ}
    (h : ¬ ∃ (y' : IdemState m₁ k₁) (x' : IdemState m₂ k₂), y'.1 = y ∧ x'.1 = x) :
    pairWeight X y x = 0 :=
  Finset.sum_eq_zero fun g _ => if_neg fun h' => h ⟨X.right g, X.left g, h'.2, h'.1⟩

/-- **Signed sums of generators are Euler characteristics.** For every type DA bimodule `X`, every
state `y` of the incoming and every state `x` of the outgoing line the sum of the proofs is the
entry of the matrix of `X` at `x` and `y`. -/
theorem pairWeight_eq_eulerMatrix (y : IdemState m₁ k₁) (x : IdemState m₂ k₂) :
    pairWeight X y.1 x.1 = DABimodule.eulerMatrix X x y := by
  classical
  let P : X.Gen → Prop := fun g => X.left g = x ∧ X.right g = y
  have h1 : ∀ p : ℤ × ℚ, (AddMonoidAlgebra.single p.2 ((p.1.negOnePow : ℤ) *
      (Module.finrank (ZMod 2) ({g : X.Gen //
        X.left g = x ∧ X.right g = y ∧ X.maslov g = p.1 ∧ X.alexander g = p.2} → ZMod 2) : ℤ)) :
        AddMonoidAlgebra ℤ ℚ) =
      ∑ g, if (X.maslov g, X.alexander g) = p then
        if P g then signedMonomial (X.maslov g) (X.alexander g) else 0 else 0 := fun p => by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype, mul_comm, ← nsmul_eq_mul,
      ← AddMonoidAlgebra.smul_single, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h : (X.maslov g, X.alexander g) = p
    · subst h
      rw [if_pos rfl]
      exact if_congr (by simp [P]) rfl rfl
    · rw [if_neg h, if_neg fun h' => h (Prod.ext h'.2.2.1 h'.2.2.2)]
  rw [DABimodule.eulerMatrix, Matrix.of_apply, Module.gradedEulerChar, finsum_congr h1,
    finsum_sum_comm _ _ fun g _ => (Set.finite_singleton (X.maslov g, X.alexander g)).subset
      fun p hp => by_contra fun h => hp (if_neg fun h' => h h'.symm)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [finsum_eq_single _ (X.maslov g, X.alexander g) fun p hp => if_neg hp.symm, if_pos rfl]
  exact if_congr (and_congr Subtype.ext_iff.symm Subtype.ext_iff.symm) rfl rfl

end Published2.Links.BorderedKnot
