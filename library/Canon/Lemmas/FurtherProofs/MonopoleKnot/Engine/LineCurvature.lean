/-
The curvature of the determinant line of a spin-c structure from that of the spinors.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Equation
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The curvature of the determinant line

The curvature of the positive spinors is the sum of a left multiplication, which comes from the
metric, and of a multiple of `i` from the right, which is the curvature of the determinant line.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.lineCurvature_eq`: the multiple.
-/

open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- **The curvature of the determinant line** from that of the positive spinors. -/
theorem SpincBundle.lineCurvature_eq {S : SpincBundle T} {i j : Fin 4} {x : M} {q : ℍ[ℝ]} {c : ℝ}
    (h : ∀ p, S.plus.curvatureMap i j x p = q * p + c • phase Complex.I p) :
    S.lineCurvature i j x = c := by
  set b := OrthonormalBasis.ofRepr Quaternion.linearIsometryEquivTuple
  have hb (i : Fin 4) : b i = toQuaternion (EuclideanSpace.single i 1) := by
    rw [OrthonormalBasis.coe_ofRepr]
    rfl
  have h1 (v : PiLp 2 fun _ : Fin 4 => ℝ) : (toQuaternion v).re = v 0 ∧
    (toQuaternion v).imI = v 1 ∧ (toQuaternion v).imJ = v 2 ∧ (toQuaternion v).imK = v 3 :=
      ⟨rfl, rfl, rfl, rfl⟩
  rw [lineCurvature, LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_four]
  simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply, h, phase_apply,
    Quaternion.inner_def, hb]
  simp [h1]
  ring

end FurtherProofs.MonopoleKnot
