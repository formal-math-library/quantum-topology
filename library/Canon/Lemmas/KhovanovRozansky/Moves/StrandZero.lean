import Canon.Lemmas.KhovanovRozansky.Moves.StrandForm
import Canon.Lemmas.MatrixFactorization.UnitDerivative

/-!
# Wirings of strands for `n = 0`

For `n = 0` the potential of `k` strands is linear, `∑ (x_{k+i} - x_i)`, so its derivative with
respect to the variable at the end of a strand is `1`.  Every graded factorization of such a
potential is contractible (`MatrixFactorization.complexEquiv_of_pderiv_eq_C`), and any two
complexes over the ends of the strands are equivalent.  In particular move II for two strands
with opposite directions holds for `n = 0`.

## Main results

* `KhovanovRozansky.complexEquiv_of_strandPotential_zero`: any two complexes of graded
  factorizations of the potential of `k ≥ 1` strands are equivalent when `n = 0`.
* `KhovanovRozansky.wiringBigonAntiparallel_zero`: move II for two strands with opposite
  directions, for `n = 0`.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

/-- For `n = 0` the potential of `k` strands is linear: its derivative with respect to the
variable at the end of a strand is `1`. -/
theorem pderiv_natAdd_strandPotential_zero {k : ℕ} (i : Fin k) :
    MvPolynomial.pderiv (Fin.natAdd k i) (strandPotential 0 k) = MvPolynomial.C 1 := by
  classical
  simp only [strandPotential, zero_add, pow_one, map_sum, map_sub, MvPolynomial.pderiv_X]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, Pi.single_eq_of_ne, sub_zero, MvPolynomial.C_1]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  · intro j _ hj
    rw [Pi.single_eq_of_ne, Pi.single_eq_of_ne, sub_zero]
    · intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · intro h
      exact hj (Fin.natAdd_injective _ _ h)
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- For `n = 0` any two complexes of graded factorizations of the potential of `k ≥ 1` strands
are equivalent: every graded factorization of this potential is contractible. -/
theorem complexEquiv_of_strandPotential_zero {k : ℕ} (hk : 0 < k)
    (X Y : CochainComplex (GradedFactorization (Fin (k + k)) 0 (strandPotential 0 k)) ℤ) :
    ComplexEquiv X Y :=
  complexEquiv_of_pderiv_eq_C (Fin.natAdd k ⟨0, hk⟩) one_ne_zero
    (pderiv_natAdd_strandPotential_zero ⟨0, hk⟩) X Y

/-- Move II on wirings for two strands with opposite directions holds for `n = 0`. -/
theorem wiringBigonAntiparallel_zero : WiringBigonAntiparallel 0 :=
  fun _ => complexEquiv_of_strandPotential_zero (by norm_num) _ _

end KhovanovRozansky
