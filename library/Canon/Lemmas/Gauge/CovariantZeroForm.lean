/-
The covariant derivative of a function, as a form of degree zero.
-/
import Canon.Gauge.TwistedCohomology
import Canon.Lemmas.Manifold.DifferentialForm.Basic

/-!
# The covariant derivative of a function

For a connection `A` on the trivial bundle and a differentiable function `s` with values in the
algebra, seen as a form of degree zero, `d_A s (v) = ds (v) + (A (v) * s - s * A (v))`.
-/

open scoped Manifold ContDiff

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The covariant exterior derivative of the form of degree zero given by a differentiable
function `s`: on a tangent vector `v` at `x` it is `ds (v) + (A (v) * s x - s x * A (v))`. -/
theorem Connection.covariantExtDeriv_constOfIsEmpty_apply (A : Connection I M G) (s : M → 𝔸)
    (x : M) (hs : MDifferentiableAt I 𝓘(ℝ, 𝔸) s x) (v : TangentSpace I x) :
    A.covariantExtDeriv
        (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (s y)) x
        ![v] =
      NormedSpace.fromTangentSpace (s x) (mfderiv I 𝓘(ℝ, 𝔸) s x v) +
        (A x ![v] * s x - s x * A x ![v]) := by
  unfold Connection.covariantExtDeriv
  rw [Pi.add_apply, ContinuousAlternatingMap.add_apply,
    Manifold.extDeriv_constOfIsEmpty_apply s x hs v, Manifold.wedgeOne_apply_zero]
  rfl

end Gauge
