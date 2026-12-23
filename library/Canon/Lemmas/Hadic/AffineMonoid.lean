/-
The coordinate ring of the monoid of affine maps of the line, as a bialgebra.
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# The bialgebra of the affine monoid

For a commutative ring `R`, the polynomial ring `R[x, y]` is the coordinate ring of the monoid of
affine maps `t ↦ x t + y` of the line, under composition:
`(x, y) ∘ (x', y') = (x x', x y' + y)`.  Its coproduct is `Δ x = x ⊗ x`,
`Δ y = x ⊗ y + y ⊗ 1`, and its counit is the value at the identity map `(1, 0)`.  It is a
commutative bialgebra that is not cocommutative.
-/

open scoped TensorProduct

namespace Hadic.AffineMonoid

variable (R : Type*) [CommRing R]

/-- The coproduct of the coordinate ring `R[x, y]` of the monoid of affine maps
`t ↦ x t + y`: `Δ x = x ⊗ x` and `Δ y = x ⊗ y + y ⊗ 1`. -/
noncomputable def comul :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R ⊗[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval ![MvPolynomial.X 0 ⊗ₜ[R] MvPolynomial.X 0,
    MvPolynomial.X 0 ⊗ₜ[R] MvPolynomial.X 1 + MvPolynomial.X 1 ⊗ₜ[R] 1]

/-- The counit of the coordinate ring of the monoid of affine maps, the value at the identity
map: `ε x = 1` and `ε y = 0`. -/
noncomputable def counit : MvPolynomial (Fin 2) R →ₐ[R] R :=
  MvPolynomial.aeval ![1, 0]

theorem comul_X_zero :
    comul R (MvPolynomial.X 0) = MvPolynomial.X 0 ⊗ₜ[R] MvPolynomial.X 0 := by
  simp [comul]

theorem comul_X_one : comul R (MvPolynomial.X 1) =
    MvPolynomial.X 0 ⊗ₜ[R] MvPolynomial.X 1 + MvPolynomial.X 1 ⊗ₜ[R] 1 := by
  simp [comul]

theorem counit_X_zero : counit R (MvPolynomial.X 0) = 1 := by simp [counit]

theorem counit_X_one : counit R (MvPolynomial.X 1) = 0 := by simp [counit]

/-- The coordinate ring of the monoid of affine maps of the line is a bialgebra. -/
@[instance_reducible]
noncomputable def bialgebra : Bialgebra R (MvPolynomial (Fin 2) R) :=
  Bialgebra.ofAlgHom (comul R) (counit R)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [comul_X_zero]
      · simp [comul_X_zero, comul_X_one, TensorProduct.add_tmul, TensorProduct.tmul_add,
          Algebra.TensorProduct.one_def, add_assoc])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [comul_X_zero, counit_X_zero]
      · simp [comul_X_one, counit_X_zero, counit_X_one])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [comul_X_zero, counit_X_zero]
      · simp [comul_X_one, counit_X_one])

end Hadic.AffineMonoid
