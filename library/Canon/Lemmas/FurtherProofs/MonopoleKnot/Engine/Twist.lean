/-
Spin-c structures with another connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TwistCurvature
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Equation

/-!
# Spin-c structures with another connection

The connections of a spin-c structure are given by real one-forms.  Each of them can be taken as the
chosen one, so that what holds for bundles with a connection holds for all of them.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.twist`: the spin-c structure with the connection given
  by a form.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.plus_deriv_twist`: its covariant derivative.
* `FurtherProofs.MonopoleKnot.SpincBundle.plus_curvatureMap_twist`: its curvature.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

theorem inner_phase_I (p q : ℍ[ℝ]) :
    ⟪phase Complex.I p, q⟫ + ⟪p, phase Complex.I q⟫ = 0 := by
  simp only [phase_apply, Quaternion.inner_def]
  simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} (S : SpincBundle T)
  {a : M → PiLp 2 fun _ : Fin 4 => ℝ} (ha : (MetricBundle.trivial T ℝ).forms.IsSmooth a)
  {φ : M → ℍ[ℝ]} {x : M}

namespace SpincBundle

/-- The spin-c structure with the connection given by a smooth form. -/
def twist : SpincBundle T where
  plus := S.plus.twist (MetricBundle.isSkewForm_smul S.isParallel_plus inner_phase_I ha)
  minus := S.minus.twist (MetricBundle.isSkewForm_smul S.isParallel_minus inner_phase_I ha)
  isParallel_plus :=
    { turn := S.isParallel_plus.turn
      form := fun hk i p => by
        simp only [MetricBundle.twist_form_apply S.isParallel_plus _ hk, S.isParallel_plus.form hk,
          map_add, map_smul] }
  isParallelPairing_clifford :=
    { turn := S.isParallelPairing_clifford.turn
      form := fun hk i v p => by
        simp only [MetricBundle.twist_form_apply S.isParallel_plus _ hk,
          MetricBundle.twist_form_apply S.isParallel_minus _ hk,
          S.isParallelPairing_clifford.form hk, map_add, map_smul, clifford_phase, add_assoc] }

theorem plus_twist : (S.twist ha).plus =
    S.plus.twist (MetricBundle.isSkewForm_smul S.isParallel_plus inner_phase_I ha) := rfl

theorem plus_deriv_twist (i : Fin 4) : (S.twist ha).plus.deriv i φ x = S.covariant a φ i x :=
  MetricBundle.deriv_twist (MetricBundle.isSkewForm_smul S.isParallel_plus inner_phase_I ha) i φ x

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]

/-- The curvature on positive spinors of the connection given by a form. -/
theorem plus_curvatureMap_twist (i j : Fin 4) (p : ℍ[ℝ]) :
    (S.twist ha).plus.curvatureMap i j x p = S.plus.curvatureMap i j x p +
      (MetricBundle.trivial T ℝ).extDeriv a i j x • phase Complex.I p := by
  rw [plus_twist]
  exact MetricBundle.curvatureMap_twist S.isParallel_plus (ha.isSmoothAt x) _ i j p

end SpincBundle

end FurtherProofs.MonopoleKnot
