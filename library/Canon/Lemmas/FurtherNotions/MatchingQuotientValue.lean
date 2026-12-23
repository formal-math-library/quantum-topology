/-
Values of the sum over the matchings of a snake graph.
-/
import Canon.Lemmas.FurtherNotions.LoopElementValue

/-!
# Values of the sum over the matchings of a snake graph

Where all variables have the value one, the quotient that belongs to a snake graph has as its value
the sum of the height monomials over the divisor.

## Main results

* `FurtherNotions.LoopElement.exists_polynomials`: the quotient as one of polynomials.
* `FurtherNotions.LoopElement.mul_valueAt_eq`: its value.
-/

open ClusterAlgebra Cluster MarkedSurface MvPolynomial
open scoped Classical ContDiff Manifold

noncomputable section

namespace FurtherNotions.LoopElement

universe u

variable {P : Type*} [CoefficientSemifield P] {n d : ℕ} {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {S₀ : SemifieldSeed P F (Fin n)} {Δ E : Type*}
  {side : Δ → Fin 3 → Fin n ⊕ E} {q : CrossingPath side d} {Pmin : Finset q.SnakeEdge}
  {J : Finset q.SnakeEdge → Finset (Fin d)} {s : P} {z : F}

/-- The quotient that belongs to a snake graph is one of polynomials. Where all variables have the
value one, the numerator has the sum of the height monomials as value. -/
theorem exists_polynomials (h : IsMatchingQuotient S₀ q Pmin J s z) :
    ∃ a b : MvPolynomial (Fin n) (MonoidAlgebra ℤ P), z * aeval S₀.x b = aeval S₀.x a ∧
      ∀ {K : Type u} [Field K] (χ : P →* K), valueAt χ 1 b = χ s ∧
        valueAt χ 1 a = ∑ Q ∈ q.perfectMatchings, χ (∏ j ∈ J Q, S₀.y (q.label j)) := by
  refine ⟨∑ Q ∈ q.perfectMatchings, C (MonoidAlgebra.of ℤ P (∏ j ∈ J Q, S₀.y (q.label j))) *
    q.matchingWeight X Q, C (MonoidAlgebra.of ℤ P s) * ∏ j, X (q.label j), ?_, fun {K} _ χ => ?_⟩
  · have hC : ∀ p : P, aeval S₀.x (C (MonoidAlgebra.of ℤ P p)) = SemifieldSeed.coeff p :=
      fun p => by simp [SemifieldSeed.coeff]
    have hW : ∀ Q, aeval S₀.x (q.matchingWeight
        (X : Fin n → MvPolynomial (Fin n) (MonoidAlgebra ℤ P)) Q) = q.matchingWeight S₀.x Q :=
      fun Q => by
        simpa using FurtherTheory.map_matchingWeight q
          (MonoidHomClass.toMonoidHom (aeval (R := MonoidAlgebra ℤ P) S₀.x)) X Q
    rw [map_mul, map_sum, hC, map_prod, mul_comm]
    simp only [aeval_X, map_mul, hC, hW]
    exact h.2.2.2
  · have hV : ∀ Q, valueAt χ 1 (q.matchingWeight
        (X : Fin n → MvPolynomial (Fin n) (MonoidAlgebra ℤ P)) Q) = 1 := fun Q => by
      refine Eq.trans ?_ (FurtherTheory.matchingWeight_one q Q)
      simpa using FurtherTheory.map_matchingWeight q
        (MonoidHomClass.toMonoidHom (valueAt χ (1 : Fin n → K))) X Q
    rw [map_mul, map_sum, valueAt_C, map_prod]
    simp only [valueAt_X, map_mul, valueAt_C, hV, Pi.one_apply, Finset.prod_const_one, mul_one,
      and_self]

/-- **The value of the quotient that belongs to a snake graph**, for values `χ` of the coefficients
and variables with the value one, whatever the polynomials `a` and `b` whose quotient it is. -/
theorem mul_valueAt_eq (h : IsMatchingQuotient S₀ q Pmin J s z) {K : Type*} [Field K] (χ : P →* K)
    {a b : MvPolynomial (Fin n) (MonoidAlgebra ℤ P)} (hab : z * aeval S₀.x b = aeval S₀.x a) :
    χ s * valueAt χ 1 a =
      (∑ Q ∈ q.perfectMatchings, χ (∏ j ∈ J Q, S₀.y (q.label j))) * valueAt χ 1 b := by
  obtain ⟨a', b', h', hv⟩ := exists_polynomials h
  have key : b' * a = a' * b := S₀.algebraicIndependent (by
    change aeval S₀.x _ = aeval S₀.x _
    rw [map_mul, map_mul, ← hab, ← h']
    ring)
  rw [← (hv χ).1, ← (hv χ).2, ← map_mul, ← map_mul, key]

end FurtherNotions.LoopElement

end
