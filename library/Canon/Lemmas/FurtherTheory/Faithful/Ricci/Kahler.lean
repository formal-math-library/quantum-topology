/-
The matrix of a Kähler metric in complex coordinates.
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The matrix of a Kähler metric

A line bundle over a complex manifold whose connection has the curvature `-2π√-1 ω` has holomorphic
frames of square norm `exp (-φ)` near every point, and the second derivatives `∂²φ / ∂z_a ∂z̄_c` are
the values of `ω` on the coordinate vectors that are collected here in a matrix.

## Main definition

* `FurtherTheory.Faithful.kahlerMatrix`
-/

open scoped Manifold

noncomputable section

namespace FurtherTheory.Faithful

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {m : ℕ}

/-- The matrix `π (ω(∂_a, √-1 ∂_c) - √-1 ω(∂_a, ∂_c))` of a two-form `ω` in the complex coordinates
given by the parametrisation `τ`. -/
def kahlerMatrix (ω : M → E → E → ℝ) (τ : (Fin m → ℂ) → M) (z : Fin m → ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a c => Real.pi *
    (ω (τ z) (mfderiv 𝓘(ℝ, Fin m → ℂ) J τ z (Pi.single a 1))
        (mfderiv 𝓘(ℝ, Fin m → ℂ) J τ z (Complex.I • Pi.single c 1 : Fin m → ℂ)) -
      Complex.I * ω (τ z) (mfderiv 𝓘(ℝ, Fin m → ℂ) J τ z (Pi.single a 1))
        (mfderiv 𝓘(ℝ, Fin m → ℂ) J τ z (Pi.single c 1)))

end FurtherTheory.Faithful
