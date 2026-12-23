import Canon.Other.Proofs.Lemmas.QuantumGroup.XMutation
import Canon.Published2.QuantumCluster.Lattice

/-!
# The exponents of a quantum X-mutation and the mutated basis

The mutation in the direction `k` of a seed with the exchange matrix `ε` replaces the basis `e i` by
`e' k = -e k` and `e' i = e i + [ε i k]₊ e k` for `i ≠ k`.  The shift of the quantum X-mutation is
the vector of the coordinates along `e k` of the differences `e' i - e i`, and its map of exponents
is the monomial part of the mutation, the linear map which carries the standard basis to the mutated
basis.
-/

namespace Published3.Links.XMutationBasis

open Published2.QuantumCluster

variable {ι : Type*} [DecidableEq ι] (ε : Matrix ι ι ℤ) (k : ι)

/-- The vectors of the mutated basis are `e i + s i • e k` for the shift `s` of the quantum
X-mutation. -/
theorem mutatedBasis_eq_add_xMutationShift {N : Type*} [AddCommGroup N] (e : ι → N) (i : ι) :
    mutatedBasis ε k e i = e i + Canon.xMutationShift ε k i • e k := by
  by_cases h : i = k
  · subst h
    simp only [mutatedBasis, Canon.xMutationShift, if_true]
    module
  · simp [mutatedBasis, Canon.xMutationShift, h]

/-- **The shift** of the quantum X-mutation has as entries the coordinates along `e k` of the
differences of the vectors of the mutated basis and those of the basis. -/
theorem xMutationShift_eq {N : Type*} [AddCommGroup N] (e : Module.Basis ι ℤ N) (i : ι) :
    Canon.xMutationShift ε k i = e.coord k (mutatedBasis ε k e i - e i) := by
  rw [mutatedBasis_eq_add_xMutationShift, add_sub_cancel_left, map_zsmul, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- **The map of exponents** of the quantum X-mutation is the monomial part of the mutation. -/
theorem xMutationExponent_eq [Fintype ι] (a : ι → ℤ) :
    Canon.xMutationExponent ε k a = monomialMap ℤ ε k a := by
  rw [monomialMap, Fintype.linearCombination_apply]
  simp only [mutatedBasis_eq_add_xMutationShift, smul_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (pi_eq_sum_univ' a) ?_
  simp only [smul_smul, ← Finset.sum_smul]
  funext j
  simp [dotProduct, Pi.single_apply, mul_comm]

end Published3.Links.XMutationBasis
