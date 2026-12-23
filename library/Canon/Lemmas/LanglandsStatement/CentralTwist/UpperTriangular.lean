import Canon.Lemmas.Hopf.BorelTwo
import Mathlib.RingTheory.Bialgebra.Hom

/-!
# The scalar matrices among the upper triangular ones

Restriction of functions on the group of the invertible upper triangular `2 × 2` matrices to the
scalar matrices is a surjective map of Hopf algebras.

## Main definition and result

* `MainEquivalence.scalarTriangular k`: the restriction.
* `MainEquivalence.scalarTriangular_surjective`: it is surjective.
-/

open BorelTwo

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace MainEquivalence

variable (k : Type*) [Field k]

/-- The restriction of functions on the upper triangular matrices to the scalar matrices, a map of
Hopf algebras to the functions on the multiplicative group. -/
def scalarTriangular : BorelTwo.CoordRing k →ₐc[k] k[T;T⁻¹] :=
  BialgHom.ofAlgHom (scalarRes k)
    (algHom_ext fun i => by
      rw [AlgHom.comp_apply, bialgebra_counitAlgHom_y, scalarRes_y]
      fin_cases i <;> simp)
    (algHom_ext fun i => by
      rw [AlgHom.comp_apply, bialgebra_comulAlgHom_y, AlgHom.comp_apply, scalarRes_y]
      fin_cases i <;> simp [scalarRes_y])

theorem scalarTriangular_surjective : Function.Surjective (scalarTriangular k) := fun f => by
  change ∃ a, scalarRes k a = f
  have hx : scalarRes k (y 0) = LaurentPolynomial.T 1 := scalarRes_y k 0
  have hd : scalarRes k (y 0 * uinv) = LaurentPolynomial.T (-1) := by
    rw [map_mul, scalarRes_uinv, hx, ← LaurentPolynomial.T_add]
    rfl
  have hT (n : ℤ) : ∃ a, scalarRes k a = LaurentPolynomial.T n := by
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact ⟨y 0 ^ m, by rw [map_pow, hx, LaurentPolynomial.T_pow, mul_one]⟩
    · exact ⟨(y 0 * uinv) ^ m, by rw [map_pow, hd, LaurentPolynomial.T_pow, mul_neg_one]⟩
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ a b⟩
  | C_mul_T n c =>
    obtain ⟨a, ha⟩ := hT n
    exact ⟨c • a, by rw [map_smul, ha, LaurentPolynomial.smul_eq_C_mul]⟩

end MainEquivalence
