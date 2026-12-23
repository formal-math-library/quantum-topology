/-
A linear automorphism makes a module a module over the Laurent polynomials.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# The module over `R[T;T⁻¹]` of a linear automorphism

* `LaurentPolynomial.exists_module_of_linearEquiv`: a linear automorphism `u` of a module `M`
  over a commutative ring `R` makes `M` a module over `R[T;T⁻¹]` in which the variable acts as
  `u` and the constants act as the scalars of `R`.
-/

open scoped LaurentPolynomial

namespace LaurentPolynomial

/-- A linear automorphism `u` of a module `M` over a commutative ring `R` makes `M` a module over
the Laurent polynomials `R[T;T⁻¹]` in which the variable acts as `u` and a constant acts as the
corresponding scalar of `R`. -/
theorem exists_module_of_linearEquiv {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : M ≃ₗ[R] M) :
    ∃ _ : Module R[T;T⁻¹] M, (∀ x : M, (T 1 : R[T;T⁻¹]) • x = u x) ∧
      ∀ (r : R) (x : M), (C r : R[T;T⁻¹]) • x = r • x := by
  let v : (Module.End R M)ˣ :=
    ⟨u.toLinearMap, u.symm.toLinearMap, by ext x; simp, by ext x; simp⟩
  let φ : Multiplicative ℤ →* Module.End R M := (Units.coeHom _).comp (zpowersHom _ v)
  refine ⟨Module.compHom M (AddMonoidAlgebra.lift R (Module.End R M) ℤ φ).toRingHom,
    fun x => ?_, fun r x => ?_⟩
  · change (AddMonoidAlgebra.lift R (Module.End R M) ℤ φ) (AddMonoidAlgebra.single 1 1) x = _
    rw [AddMonoidAlgebra.lift_single, one_smul]
    simp [φ, v]
  · change (AddMonoidAlgebra.lift R (Module.End R M) ℤ φ) (AddMonoidAlgebra.single 0 r) x = _
    rw [AddMonoidAlgebra.lift_single]
    simp [φ]

end LaurentPolynomial
