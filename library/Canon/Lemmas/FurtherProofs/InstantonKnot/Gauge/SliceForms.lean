/-
One-forms on the slices of a cylinder as one-forms on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProdParallel

/-!
# One-forms on the slices of a cylinder

A one-form on a cylinder has a part along the slices, and a one-form on the slices is one on the
cylinder.  Both maps are parallel.

## Main definitions

* `FurtherProofs.InstantonKnot.tailForm`: the part of a one-form along the slices.
* `FurtherProofs.InstantonKnot.headForm`: a one-form on the slices as one on the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isParallel_tailForm`,
  `FurtherProofs.InstantonKnot.MetricBundle.isParallel_headForm`: they are parallel.
-/

open scoped Manifold ContDiff
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot

section Maps

variable (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The part of a one-form along the slices. -/
def tailForm : (PiLp 2 fun _ : Fin (n + 1) => V) →ₗ[ℝ] PiLp 2 fun _ : Fin n => V :=
  (WithLp.sndL 2 ℝ V (PiLp 2 fun _ : Fin n => V)).toLinearMap ∘ₗ
    (consForm n V).symm.toLinearEquiv.toLinearMap

/-- A one-form on the slices as one on the cylinder. -/
def headForm : (PiLp 2 fun _ : Fin n => V) →ₗ[ℝ] PiLp 2 fun _ : Fin (n + 1) => V :=
  (consForm n V).toLinearEquiv.toLinearMap ∘ₗ
    (WithLp.linearEquiv 2 ℝ (V × PiLp 2 fun _ : Fin n => V)).symm.toLinearMap ∘ₗ
      (0 : (PiLp 2 fun _ : Fin n => V) →ₗ[ℝ] V).prod .id

variable {n V}

@[simp]
theorem tailForm_apply (a : PiLp 2 fun _ : Fin (n + 1) => V) (i : Fin n) :
    tailForm n V a i = a i.succ := rfl

theorem headForm_apply (b : PiLp 2 fun _ : Fin n => V) :
    headForm n V b = toLp 2 (Fin.cons 0 b) := rfl

theorem norm_headForm (b : PiLp 2 fun _ : Fin n => V) : ‖headForm n V b‖ = ‖b‖ := by
  refine ((consForm n V).norm_map _).trans ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
  rw [prod_norm_sq_eq_of_L2]
  exact (congrArg (· + _) (by simp)).trans (zero_add _)

theorem norm_tailForm_le (a : PiLp 2 fun _ : Fin (n + 1) => V) : ‖tailForm n V a‖ ≤ ‖a‖ :=
  (WithLp.norm_snd_le _ _).trans_eq ((consForm n V).symm.norm_map a)

end Maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace MetricBundle

section

variable {n : ℕ} {T : MetricFrame I N n} (F : MetricBundle T V)

theorem isParallel_tailForm : IsParallel F.cylinder.forms F.forms.cylinder (tailForm n V) :=
  isParallel_sndL.comp ((F.isParallel_cylinder_prod F.forms).comp F.isParallel_consForm.symm)

theorem isParallel_headForm : IsParallel F.forms.cylinder F.cylinder.forms (headForm n V) :=
  F.isParallel_consForm.comp
    { turn {k p} _ b := congrArg (fun v => toLp 2 (v, F.forms.turn k p.2 b))
        (map_zero (F.turn k p.2))
      form {k p} _ i b := by
        refine Fin.cases rfl (fun i => ?_) i
        exact congrArg (fun v => toLp 2 (v, F.forms.form k i p.2 b)) (map_zero (F.form k i p.2)) }

end

end MetricBundle

end FurtherProofs.InstantonKnot
