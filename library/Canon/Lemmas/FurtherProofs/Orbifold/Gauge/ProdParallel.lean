/-
Parallel maps to the sum of two bundles over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Prod

/-!
# Parallel maps and sums over orbifolds

A map to the sum of two metric bundles over an orbifold is parallel if its parts are.

## Main result

* `FurtherProofs.Orbifold.IsParallel.toLp_prod`: maps to a sum.
-/

open scoped Manifold

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''}

/-- The difference of two parallel maps is parallel. -/
theorem IsParallel.sub {L L' : V →ₗ[ℝ] V'} (hL : IsParallel F F' L) (hL' : IsParallel F F' L') :
    IsParallel F F' (L - L') := InstantonKnot.IsParallel.sub hL hL'

/-- **Maps to a sum** are parallel if their parts are. -/
theorem IsParallel.toLp_prod [FiniteDimensional ℝ V'] {L : V'' →ₗ[ℝ] V} {L' : V'' →ₗ[ℝ] V'}
    (hL : IsParallel F'' F L) (hL' : IsParallel F'' F' L') : IsParallel F'' (F.prod F')
      ((WithLp.linearEquiv 2 ℝ (V × V')).symm.toLinearMap ∘ₗ L.prod L') :=
  InstantonKnot.IsParallel.toLp_prod hL hL'

end FurtherProofs.Orbifold
