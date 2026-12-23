import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates
import Canon.Lemmas.LaurentPolynomial.LogDeRham
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Smooth.Basic

/-!
# The coordinate of the multiplicative group

The Laurent polynomials over a field are smooth, with coordinate `T` and coordinate derivation
`d/dT`, whose kernel is the constants and whose image is the Laurent polynomials without residue.

## Main definitions

* `DerivedGeometry.CoordinateSystem.laurent k`: the coordinate.

## Main results

* `DerivedGeometry.CoordinateSystem.smooth_laurent`: smoothness.
* `DerivedGeometry.CoordinateSystem.laurent_deriv`: the coordinate derivation.
* `LaurentPolynomial.exists_residue`: the cokernel of `d/dT`.
-/

universe u

open Polynomial LaurentPolynomial

noncomputable section

namespace DerivedGeometry.CoordinateSystem

variable (k : Type u) [Field k]

/-- The scalars of the Laurent polynomials are those of the polynomials. -/
theorem isScalarTower_laurent : IsScalarTower k k[X] k[T;T⁻¹] :=
  IsScalarTower.of_algebraMap_eq fun r => (Polynomial.toLaurent_C r).symm

attribute [local instance] isScalarTower_laurent

/-- The coordinate of the affine line. -/
def polynomialLine : CoordinateSystem k k[X] (Fin 1) where
  coord _ := Polynomial.X
  basis := (Module.Basis.singleton (Fin 1) k[X]).map (KaehlerDifferential.polynomialEquiv k).symm
  basis_apply _ := by simp

/-- **The coordinate `T` of the multiplicative group.** -/
def laurent : CoordinateSystem k k[T;T⁻¹] (Fin 1) :=
  (polynomialLine k).localization (Submonoid.powers (Polynomial.X : k[X])) k[T;T⁻¹]

/-- The coordinate is `T`. -/
theorem laurent_coord (i : Fin 1) : (laurent k).coord i = T 1 :=
  Polynomial.toLaurent_X

/-- The multiplicative group is smooth. -/
theorem smooth_laurent : Algebra.Smooth k k[T;T⁻¹] := by
  have : Algebra.Smooth k[X] k[T;T⁻¹] := Algebra.Smooth.of_isLocalization_Away (Polynomial.X : k[X])
  have : Algebra.Smooth k k[X] := {}
  exact Algebra.Smooth.comp k k[X] k[T;T⁻¹]

/-- The derivative, as a derivation. -/
def derivativeDerivation : Derivation k k[T;T⁻¹] k[T;T⁻¹] :=
  Derivation.mk' LaurentPolynomial.derivative fun f g => by
    rw [LaurentPolynomial.derivative_mul, smul_eq_mul, smul_eq_mul]
    ring

/-- **The coordinate derivation is `d/dT`.** -/
theorem laurent_deriv (i : Fin 1) (f : k[T;T⁻¹]) :
    (laurent k).deriv i f = LaurentPolynomial.derivative f := by
  have h : (laurent k).deriv i = derivativeDerivation k := (laurent k).derivation_ext fun j => by
    rw [deriv_coord, if_pos (Subsingleton.elim i j)]
    change 1 = LaurentPolynomial.derivative ((laurent k).coord j)
    rw [laurent_coord, derivative_TB, sub_self, T_zero, one_smul]
  exact Derivation.congr_fun h f

end DerivedGeometry.CoordinateSystem

namespace LaurentPolynomial

variable {k : Type u} [Field k] [CharZero k]

/-- **The classes of Laurent polynomials modulo derivatives are the residues.** -/
theorem exists_residue : ∃ b : k[T;T⁻¹] →ₗ[k] k, Function.Surjective b ∧
    LinearMap.ker b = LinearMap.range (derivative (R := k)) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  let m : k[T;T⁻¹] →ₗ[k] k[T;T⁻¹] := LinearMap.mulLeft k (T 1)
  refine ⟨constantCoeff k ∘ₗ m, ?_, ?_⟩
  · refine fun a => ⟨T (-1) * constants k a, ?_⟩
    change constantCoeff k (T 1 * (T (-1) * constants k a)) = a
    rw [← mul_assoc, ← T_add, add_neg_cancel, T_zero, one_mul]
    exact LinearMap.congr_fun (constantCoeff_comp_constants k) a
  · ext f
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hf
      change constantCoeff k (m f) = 0 at hf
      refine ⟨logDerivInv k (m f), ?_⟩
      have h := LinearMap.congr_fun (logDeriv_comp_inv k) (m f)
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hf, map_zero,
        add_zero, LinearMap.id_apply] at h
      exact (isUnit_T 1).mul_left_cancel h
    · rintro ⟨g, rfl⟩
      exact LinearMap.congr_fun (constantCoeff_comp_logDeriv k) g

end LaurentPolynomial
