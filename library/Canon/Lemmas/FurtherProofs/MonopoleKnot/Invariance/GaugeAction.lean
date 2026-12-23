/-
Gauge transformations act on the solutions of the Seiberg-Witten equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.SolutionSpace
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.GaugeGroup
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.DistanceBounds
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# The action of gauge transformations on solutions

The bounded gauge transformations act on the solutions of the Seiberg-Witten equations by isometries
for the distance in `L²_2`, and the orbits are the classes of gauge equivalence.

## Main definition

* `FurtherProofs.MonopoleKnot.SolutionSpace P K`: the space of the solutions, with this distance.

## Main result

* `FurtherProofs.MonopoleKnot.SolutionSpace.exists_smul_eq_iff`: the orbits.
-/

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {Λ Φ : Type*} [Zero Φ]

/-- The space of the solutions in `K`. -/
def SolutionSpace (P : Problem S.theory Λ Φ) (K : Set (Λ × (M → PairSpace))) : Type _ :=
  P.SolutionSpace K

variable {P : Problem S.theory Λ Φ} {K : Set (Λ × (M → PairSpace))}

namespace SolutionSpace

section Distance

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup Λ]

/-- The distance of the parameters and of the fields in `L²_2`. -/
instance : PseudoEMetricSpace (SolutionSpace P K) where
  edist z w := max (edist z.parameter w.parameter) (S.distance z.field w.field)
  edist_self z := by simp [SpincBundle.distance_self]
  edist_comm z w := by simp only [edist_comm z.parameter, SpincBundle.distance_comm z.field]
  edist_triangle z w v := max_le
    ((edist_triangle _ w.parameter _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((SpincBundle.distance_triangle z.isSolution.isField.1 w.isSolution.isField.1
      v.isSolution.isField.1).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

end Distance

variable [P.IsInvariant K]

instance : SMul (boundedGaugeGroup T) (SolutionSpace P K) where
  smul g z := ⟨(z.parameter, turn g z.field), Problem.IsInvariant.mem_solutions z.2
    (isField_turn g z.isSolution.isField) ⟨_, g.2.1, fun x => (g.1 x).norm_coe, rfl⟩⟩

theorem parameter_smul (g : boundedGaugeGroup T) (z : SolutionSpace P K) :
    (g • z).parameter = z.parameter := rfl

theorem field_smul (g : boundedGaugeGroup T) (z : SolutionSpace P K) :
    (g • z).field = turn g z.field := rfl

instance : MulAction (boundedGaugeGroup T) (SolutionSpace P K) where
  one_smul z := Problem.SolutionSpace.ext rfl (gauge_one z.field)
  mul_smul g h z := Problem.SolutionSpace.ext (by simp only [parameter_smul])
    (gauge_gauge (g.2.1.mdifferentiable (by simp)) (h.2.1.mdifferentiable (by simp))
      (fun x => (g.1 x).coe_ne_zero) (fun x => (h.1 x).coe_ne_zero) z.field).symm

/-- **The orbits are the classes of gauge equivalence.** -/
theorem exists_smul_eq_iff {z w : SolutionSpace P K} : (∃ g : boundedGaugeGroup T, g • z = w) ↔
    z.parameter = w.parameter ∧ IsGaugeEquivalent T z.field w.field := by
  refine ⟨fun ⟨g, hg⟩ => hg ▸ ⟨rfl, _, g.2.1, fun x => (g.1 x).norm_coe, rfl⟩, fun ⟨h, h'⟩ => ?_⟩
  obtain ⟨g, hg⟩ := exists_turn_eq z.isSolution.isField w.isSolution.isField h'
  exact ⟨g, Problem.SolutionSpace.ext h hg⟩

instance [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup Λ] : IsIsometricSMul (boundedGaugeGroup T) (SolutionSpace P K) where
  isometry_smul g z w := congrArg (max (edist z.parameter w.parameter))
    (SpincBundle.distance_gauge z.isSolution.isField.1 w.isSolution.isField.1 g.2.1
      fun x => (g.1 x).norm_coe)

end SolutionSpace

end FurtherProofs.MonopoleKnot
