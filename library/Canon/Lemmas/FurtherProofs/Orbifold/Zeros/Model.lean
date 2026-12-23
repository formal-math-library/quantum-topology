/-
Coordinates in which a move is linear.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt

/-!
# Linear models of moves

Near a fixed point of an involution there are coordinates of the manifold and of a bundle over it in
which the involution is linear.  So sections over an orbifold are maps which commute with linear
involutions.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.LinearModel`: such coordinates.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Coordinates of the manifold over an orbifold and of a bundle in which a move is linear. -/
structure MetricBundle.LinearModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (F : MetricBundle T V)
    (m : Move I X) where
  /-- The coordinates of the manifold. -/
  chart : OpenPartialHomeomorph (Cover I X) (EuclideanSpace ℝ (Fin n))
  /-- The radius of the ball of the coordinates. -/
  radius : ℝ
  /-- The coordinates of the fibres. -/
  turn : Cover I X → V ≃L[ℝ] V
  /-- The move in the coordinates. -/
  onBase : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)
  /-- The action on the fibres in the coordinates. -/
  onFibre : V →L[ℝ] V
  target_eq : chart.target = Metric.ball 0 radius
  contMDiffOn_chart : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ chart chart.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ chart.symm chart.target
  isSmoothAt_iff {f : Cover I X → V} {u : Cover I X} : u ∈ chart.source →
    (F.cover.IsSmoothAt f u ↔ ContMDiffAt I 𝓘(ℝ, V) ∞ (fun z => turn z (f z)) u)
  chart_move {u : Cover I X} : u ∈ chart.source → chart (move m u) = onBase (chart u)
  turn_move {u : Cover I X} : u ∈ chart.source → u ∈ regular →
    ∀ v, turn (move m u) v = onFibre (turn u v)

end FurtherProofs.Orbifold
