import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.CubicDensity
import Canon.Published2.CartanForm.Pullback
import Mathlib.Analysis.Matrix.Normed

/-!
# The density of the complex volume

The density that the proofs integrate over a region of hyperbolic 3-space to get the complex volume
of a representation in `SL(n, ℂ)` is the value, on the coordinate vectors, of the official
pulled-back three-form of the bilinear form `(1/2) Tr`.

## Main results

* `Published2.Links.CartanForm.cubicDensity_eq_pullback`: the density of the proofs is the official
  one.
-/

open scoped MatrixGroups Matrix.Norms.Operator

namespace Published2.Links.CartanForm

/-- The bilinear form `(1/2) Tr (X Y)` on complex matrices. -/
noncomputable def halfTraceForm (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℂ :=
  (LinearMap.mul ℝ _).compr₂ ((1 / 2 : ℂ) • Matrix.traceLinearMap (Fin n) ℝ ℂ)

/-- **The density of the complex volume.** For every map of hyperbolic 3-space to `SL(n, ℂ)` the
density `FiniteTypeFoundations.cubicDensity` is the value of the official pulled-back three-form of
`(1/2) Tr` on the coordinate vectors. -/
theorem cubicDensity_eq_pullback {n : ℕ} (f : Hyperbolic.UpperHalfSpace → SL(n, ℂ)) (x : ℂ × ℝ) :
    FiniteTypeFoundations.cubicDensity f x =
      Published2.CartanForm.pullback (halfTraceForm n)
        (fun y => Matrix.of (FiniteTypeFoundations.matrixEntries f y)) x
          (1, 0) (Complex.I, 0) (0, 1) := by
  simp only [Published2.CartanForm.pullback, ← Matrix.nonsing_inv_eq_ringInverse]
  exact neg_mul _ _

end Published2.Links.CartanForm
