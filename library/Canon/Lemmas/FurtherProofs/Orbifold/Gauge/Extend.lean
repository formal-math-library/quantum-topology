/-
Isomorphisms of bundles over partial homeomorphisms of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Extend
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Identification

/-!
# Isomorphisms of bundles over orbifolds

A partial homeomorphism `j` of orbifolds and isometries `U x` of the fibres over `x` and `j x` are
an isomorphism of two bundles if near each point they lift to an isomorphism of the bundles over the
manifolds.  Over the other singular points the fibres are turned by the isotropy, so the maps `U x`
are those of the lift only at the regular points and at the chosen point over the given one.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.IsCoveredLift`: the isomorphism over a lift of `j`.
* `FurtherProofs.Orbifold.MetricBundle.IsCovered`: isomorphisms of bundles over `j`.
-/

open Set

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The isometries `W` are an isomorphism of the bundles over the manifolds, over the lift `e` of
`j` near `x`.  At the regular points and at the chosen point over `x` they are given by `U`. -/
structure IsCoveredLift (F' : MetricBundle T' V) (F : MetricBundle T V)
    (j : OpenPartialHomeomorph X' X) (U : X' → V ≃ₗᵢ[ℝ] V) (x : X')
    (e : OpenPartialHomeomorph (Cover I' X') (Cover I X)) (W : Cover I' X' → V ≃ₗᵢ[ℝ] V) : Prop
    extends OrbifoldSpace.IsLift j x e where
  isCovered : F'.cover.IsCovered F.cover e W
  apply_eq {y : Cover I' X'} : y ∈ e.source → y ∈ insert (lift x) regular → W y = U (proj y)

/-- The maps `U x` are an isomorphism of the bundles `F'` and `F` over `j`. -/
def IsCovered (F' : MetricBundle T' V) (F : MetricBundle T V) (j : OpenPartialHomeomorph X' X)
    (U : X' → V ≃ₗᵢ[ℝ] V) : Prop :=
  ∀ x ∈ j.source, ∃ e W, F'.IsCoveredLift F j U x e W

end FurtherProofs.Orbifold.MetricBundle
