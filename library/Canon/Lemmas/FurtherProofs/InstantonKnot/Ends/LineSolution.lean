/-
Gradient lines as solutions on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Velocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceForms

/-!
# Gradient lines as solutions

A gradient line of the perturbed Chern-Simons function solves the perturbed equation of
anti-self-duality on the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsConnectionPath.selfDualCurvature_pathForm`: the
  self-dual curvature of a path of connections.
* `FurtherProofs.InstantonKnot.SliceTerm.IsFlowLine.selfDualCurvature_add_eq_zero`: gradient lines
  are solutions.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

theorem norm_pathForm {N : Type*} {n : ℕ} (a : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (p : ℝ × N) :
    ‖pathForm a p‖ = ‖a p.1 p.2‖ :=
  norm_headForm (a p.1 p.2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [I.Boundaryless] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The self-dual curvature of a path of connections.** -/
theorem QuaternionBundle.IsConnectionPath.selfDualCurvature_pathForm (hA : F.IsConnectionPath A)
    (t : ℝ) (x : N) (i : Fin 3) : F.cylinder.selfDualCurvature (pathForm A) i (t, x) =
      pathVelocity A t x i + F.curvature (A t) (i + 1) (i + 2) x := by
  have hd := hA.isConnection_pathForm.1.isDiffAt (t, x)
  have h1 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ]) i).hasFDerivAt.comp_hasDerivAt t
    (MetricBundle.hasDerivAt_cylinder (hA.isSmooth.isDiffAt (t, x))).differentiableAt.hasDerivAt
  have h2 : F.deriv i (fun _ => 0) x = 0 := congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i)
    (MetricBundle.gradient_eq_zero_of_notMem_tsupport (F := F.toMetricBundle) (by simp))
  have h3 : F.cylinder.curvature (pathForm A) 0 i.succ (t, x) =
      _root_.deriv (fun s => A s x i) t - F.deriv i (fun _ => 0) x + ⁅(0 : ℍ[ℝ]), A t x i⁆ :=
    F.curvature_cylinder_zero hd i
  have h4 : F.cylinder.curvature (pathForm A) (i + 1).succ (i + 2).succ (t, x) =
    F.curvature (A t) (i + 1) (i + 2) x := F.curvature_cylinder_succ hd _ _
  rw [QuaternionBundle.selfDualCurvature, PropertyP.selfDual, h3, h4, h2, sub_zero, Ring.lie_def,
    zero_mul, mul_zero, sub_zero, add_zero]
  exact congrArg (· + _) h1.deriv

/-- **Gradient lines are solutions** on the cylinder. -/
theorem SliceTerm.IsFlowLine.selfDualCurvature_add_eq_zero [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace N] [BorelSpace N] {S : SliceTerm F} {s : Set ℝ} (h : S.IsFlowLine s A) {t : ℝ}
    (ht : t ∈ s) (x : N) (i : Fin 3) :
    F.cylinder.selfDualCurvature (pathForm A) i (t, x) + S.toFun (A t) x i = 0 := by
  rw [h.isConnectionPath.selfDualCurvature_pathForm, show pathVelocity A t x = _ from
    (h.hasDerivAt t ht x).deriv, PiLp.neg_apply, S.gradient_apply]
  abel

end FurtherProofs.InstantonKnot
