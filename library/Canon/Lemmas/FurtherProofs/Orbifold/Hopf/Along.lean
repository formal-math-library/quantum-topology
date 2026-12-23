/-
Pieces of an orbifold over which a bundle is that of two complex functions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HopfParts

/-!
# Pieces with the bundle of a Hopf map

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfAlong F o ψ j`: the piece `j` of the orbifold is
  an oriented manifold `M`, and over it `F` is the bundle of the Hopf map `ψ` on `M`.
-/

open scoped Manifold ContDiff Quaternion

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] {n : ℕ}
  {T : MetricFrame I X n}

/-- Over the piece `j`, which is the oriented manifold `M`, the bundle `F` is that of the Hopf map
`ψ`. -/
def QuaternionBundle.IsHopfAlong (F : QuaternionBundle T) (o : Manifold.Orientation J M)
    (ψ : M → ℂ × ℂ) (j : OpenPartialHomeomorph M X) : Prop :=
  ∃ (_ : OrbifoldSpace J M) (T' : MetricFrame J M n) (F' : QuaternionBundle T')
    (U V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), F'.IsHopfOver o ψ U ∧ T'.IsPositive T j ∧
      (∀ x p q, V x (p * q) = V x p * V x q) ∧ F'.toMetricBundle.IsCovered F.toMetricBundle j V

end FurtherProofs.Orbifold
