/-
Instantons on a half cylinder in temporal gauge.
-/
import Canon.Lemmas.Gauge.HalfCylinder.GaugeInvariance

/-!
# The temporal gauge of an instanton

The gauge transformation to temporal gauge preserves anti-self-duality and, for `SU(n)` and
`SO(n)`, the energy.

## Main result

* `Gauge.MatrixBundle.HalfCylinderConnection.exists_temporal_of_antiSelfDual`.
-/

open Bundle
open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.MatrixBundle.HalfCylinderConnection

attribute [local instance] Matrix.normedAlgebraReal

universe w

variable {N : ℕ} [NeZero N] {𝕜 : Type} [RCLike 𝕜]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {P : MatrixBundle.{w} (𝓡 3) M (Matrix.specialUnitaryGroup (Fin N) 𝕜)}

/-- **The temporal gauge of an instanton.**  An anti-self-dual connection is gauge equivalent to
one with zero coefficient of `dt` that is anti-self-dual and has the same energy. -/
theorem exists_temporal_of_antiSelfDual {A : HalfCylinderConnection P}
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    {o : Manifold.Orientation (𝓡 3) M} (hA : A.IsAntiSelfDual g o) :
    ∃ A' : HalfCylinderConnection P, A.GaugeEquivalent A' ∧
      (∀ i t x, A'.temporal i t x = 0) ∧ A'.IsAntiSelfDual g o ∧ A'.energy g = A.energy g :=
  have ⟨_, hu⟩ := A.exists_isTemporalGauge
  have : CompleteSpace (Matrix (Fin N) (Fin N) 𝕜) := FiniteDimensional.complete 𝕜 _
  ⟨hu.transformed, ⟨hu.gauge, hu.carries⟩, fun _ _ _ => rfl,
    GaugeTransformation.Carries.isAntiSelfDual hu.carries hA,
    GaugeTransformation.Carries.energy_eq hu.carries g⟩

end Gauge.MatrixBundle.HalfCylinderConnection

end
