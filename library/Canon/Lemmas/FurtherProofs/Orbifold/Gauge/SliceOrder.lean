/-
The covariant derivatives of the slices of a section over a cylinder over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.OrderSize

/-!
# Covariant derivatives on the slices of a cylinder over an orbifold

The covariant derivatives of a section over a cylinder contain those of its slices and those of its
derivatives in the direction of the line.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.orderSize_deriv_zero_le`: derivatives in the direction of
  the line.
* `FurtherProofs.Orbifold.MetricBundle.orderSize_slice_le`: the slices.
-/

open scoped Manifold

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open InstantonKnot (consForm tailForm norm_tailForm_le)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The derivative in the direction of the line.** -/
theorem orderSize_deriv_zero_le (F : MetricBundle T V) (m : ℕ) {f : ℝ × X → V}
    (hf : F.cylinder.IsSmooth f) (p : ℝ × X) :
    F.cylinder.orderSize m (F.cylinder.deriv 0 f) p ≤ F.cylinder.orderSize (m + 1) f p :=
  ((isParallel_fstL.comp ((F.isParallel_cylinder_prod F.forms).comp
    F.isParallel_consForm.symm)).orderSize_le (fun v => (WithLp.norm_fst_le _ _).trans_eq
      ((consForm n V).symm.norm_map v)) m (isSmooth_gradient hf) p).trans le_add_self

/-- **The slices.** -/
theorem orderSize_slice_le (F : MetricBundle T V) (m : ℕ) {f : ℝ × X → V}
    (hf : F.cylinder.IsSmooth f) (t : ℝ) (x : X) :
    F.orderSize m (fun y => f (t, y)) x ≤ F.cylinder.orderSize m f (t, x) := by
  induction m generalizing V with
  | zero => exact le_rfl
  | succ m ih =>
    have hg := isSmooth_gradient hf
    have h1 : F.gradient (fun y => f (t, y)) =
        fun y => tailForm n V (F.cylinder.gradient f (t, y)) := funext fun y =>
      PiLp.ext fun i => (cylinder_deriv_succ (hf.isDiffAt (t, y)) i).symm
    rw [orderSize_succ, orderSize_succ, h1]
    exact add_le_add le_rfl ((ih F.forms (F.isParallel_tailForm.isSmooth hg)).trans
      (F.isParallel_tailForm.orderSize_le norm_tailForm_le m hg (t, x)))

end FurtherProofs.Orbifold.MetricBundle
