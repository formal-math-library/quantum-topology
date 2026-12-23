/-
Riemannian bifolds of foams.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.CylinderSpace

/-!
# Riemannian bifolds of foams

The bifold of a foam with its Hopf link is in normal coordinates along the facets and seams, and it
is a flat cone at the tetrahedral points.

## Main definitions

* `FoamBifolds.IsFoamAtlas`: bifolds in normal coordinates off the tetrahedral points.
* `FoamBifolds.IsFlatConeAt`: points at which a Riemannian bifold is a flat cone.
* `FoamBifolds.IsFoamMetric`: the Riemannian bifolds of a foam.
-/

open InstantonWeb
open scoped Manifold

namespace FoamBifolds

/-- At the point `p` the Riemannian bifold is the quotient of flat four-space by the even sign
changes of its axes. -/
def IsFlatConeAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 4 I M S} (g : BifoldMetric A) (p : M) : Prop :=
  ∃ ψ : SpaceTime → M, ψ 0 = p ∧ GaugeAnalysis.TetrahedralCone.metric.IsIsometryAt g ψ 0

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {ρ : ℝ → ℝ}

/-- The bifold is in normal coordinates along the foam and the Hopf link, except at the tetrahedral
points. -/
def IsFoamAtlas (A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ)) : Prop :=
  ∀ p ∈ foamSharpSet F ρ, p ∉ toCylinder '' F.tetrahedralPoints → A.IsConicalAt p

/-- The Riemannian bifold is in normal coordinates along the foam and the Hopf link, and it is a
flat cone at the tetrahedral points. -/
def IsFoamMetric {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ)}
    (g : BifoldMetric A) : Prop :=
  IsFoamAtlas A ∧ ∀ q ∈ F.tetrahedralPoints, IsFlatConeAt g (toCylinder q)

end FoamBifolds
