/-
The graph sums of the resolved conifold with marked points at the two fixed points.
-/
import Canon.Lemmas.GromovWitten.AnyLift.Marks
import Canon.Lemmas.TopologicalVertex.Gluing.Diagrams

/-!
# Sums over covers with marked points at both ends

A torus acts on the resolved conifold with the weights `1` and `-1` on the tangent lines of the line
at its fixed points, with `a` and `a + 1` on the fibres of the one summand of the normal bundle, and
with `b` and `b + 1` on those of the other.  The sum over all graphs of degree `d`, connected or not,
runs over the cycle types of the covers.  Here there are marked points at both fixed points.

## Main definitions

* `GromovWitten.AnyLift.coverWeight`: the factor of the covers of a cycle type.
* `GromovWitten.AnyLift.coverFlags`: their flags at a fixed point.
* `GromovWitten.AnyLift.twoSidedSum`: the sum with marked points at both ends.
-/

noncomputable section

open Finset GraphSum SymmetricFunction TopologicalVertex

namespace GromovWitten.AnyLift

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The factor of the covers of a cycle type: `∏ (-E_m) ^ n / n!`, where `n` covers have the degree
`m` and the contribution `E_m`. -/
def coverWeight (a b : K) (μ : ℕ →₀ ℕ) : K :=
  μ.prod fun j n => invFactorial n * (-edgeContribution 1 a b (-1) (-1) (j + 1)) ^ n

/-- The flags of the covers of a cycle type at a fixed point. -/
def coverFlags (μ : ℕ →₀ ℕ) : Multiset (Fin 3 × ℕ) :=
  (cycleParts μ).map (Prod.mk 0)

/-- **The sum over the graphs of degree `d`** with the marked points `k` at the one fixed point and
`k'` at the other. -/
def twoSidedSum (a b : K) (d : ℕ) (k k' : Multiset ℕ) : LaurentSeries K :=
  ∑ μ ∈ cycleTypes d, HahnSeries.C (coverWeight a b μ) *
    (markedAmplitude ![1, a, b] (coverFlags μ) k *
      markedAmplitude ![-1, a + 1, b + 1] (coverFlags μ) k')

end GromovWitten.AnyLift
