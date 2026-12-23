/-
The coefficient of a disc of a conormal torus.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.OfficialCount

/-!
# The coefficient of a disc

The sign, the exponent of `U` and the classes of the boundary arcs of a disc of a conormal torus
give the monomial of its weight.

## Main results

* `KnotContact.fibreScalar_mul_prod_torusScalar`: the coefficient.
-/

open scoped LaurentPolynomial

noncomputable section

namespace KnotContact

/-- The powers of the units among the coefficients. -/
theorem coe_weightUnit_zpow (i : Fin 3) (z : ℤ) :
    ((weightUnit i ^ z : Coefficientˣ) : Coefficient) =
      AddMonoidAlgebra.single (Finsupp.single i z) 1 := by
  rw [weightUnit, ← map_zpow, ← map_zpow, ← ofAdd_zsmul, Finsupp.smul_single, zsmul_one,
    Int.cast_id]
  rfl

/-- The coefficient of a disc with the arc classes `A`, the sign `s` and the exponent `k`. -/
theorem fibreScalar_mul_prod_torusScalar {n : ℕ} (A : Fin n → Fin 2 → ℤ) {m : Fin 3 → ℤ}
    (hm : ∀ l : Fin 2, m l.castSucc = ∑ j, A j l) (s : ℤ) :
    fibreScalar (s • LaurentPolynomial.T (m 2)) *
        ∏ j, torusScalar (Multiplicative.ofAdd (A j 0, A j 1)) =
      AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm m) s := by
  have h1 : fibreScalar (s • LaurentPolynomial.T (m 2)) =
      AddMonoidAlgebra.single (Finsupp.single 2 (m 2)) s := by
    rw [map_zsmul, fibreScalar, LaurentPolynomial.eval₂_T, coe_weightUnit_zpow]
    simp
  have h2 : ∏ j, torusScalar (Multiplicative.ofAdd (A j 0, A j 1)) =
      AddMonoidAlgebra.single (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)) 1 := by
    have h3 : ∑ j, (A j 0, A j 1) = (m 0, m 1) :=
      Prod.ext (Prod.fst_sum.trans (hm 0).symm) (Prod.snd_sum.trans (hm 1).symm)
    rw [← map_prod, ← ofAdd_sum, h3]
    refine (Units.val_mul _ _).trans ?_
    rw [coe_weightUnit_zpow, coe_weightUnit_zpow, AddMonoidAlgebra.single_mul_single, mul_one]
    rfl
  rw [h1, h2, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  ext i
  fin_cases i <;> simp

end KnotContact

end
