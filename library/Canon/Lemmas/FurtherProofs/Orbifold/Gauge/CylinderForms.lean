/-
One-forms on a cylinder over an orbifold as paths of functions and forms on the slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Prod
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Torsion

/-!
# One-forms on a cylinder over an orbifold

A one-form on the cylinder over a Riemannian orbifold is a path of pairs of a function and a
one-form on the slice.  This identification preserves the metrics and the connections.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isParallel_consForm`: the identification is parallel.
* `FurtherProofs.Orbifold.MetricBundle.extDeriv_cylinder_zero`,
  `FurtherProofs.Orbifold.MetricBundle.extDeriv_cylinder_succ`,
  `FurtherProofs.Orbifold.MetricBundle.divergence_cylinder`: the exterior derivative and the
  divergence.
-/

open scoped Manifold ContDiff
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (consForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']

/-- The inverse of a parallel map is parallel. -/
theorem IsParallel.symm {F : MetricBundle T V} {F' : MetricBundle T V'} {L : V ≃ₗᵢ[ℝ] V'}
    (hL : IsParallel F F' L.toLinearEquiv.toLinearMap) :
    IsParallel F' F L.symm.toLinearEquiv.toLinearMap :=
  InstantonKnot.IsParallel.symm hL

namespace MetricBundle

/-- The slices of a differentiable section are differentiable. -/
theorem IsDiffAt.slice {F : MetricBundle T V} {f : ℝ × X → V} {p : ℝ × X}
    (hf : F.cylinder.IsDiffAt f p) : F.IsDiffAt (fun x => f (p.1, x)) p.2 :=
  ContMDiffAt.comp (f := fun y : Cover I X => (p.1, y)) (OrbifoldSpace.lift p.2) hf
    (contMDiffAt_const.prodMk contMDiffAt_id)

variable [FiniteDimensional ℝ V']

/-- The sum of two bundles over the slice, pulled back to the cylinder. -/
theorem isParallel_cylinder_prod (F : MetricBundle T V) (F' : MetricBundle T V') :
    IsParallel (F.prod F').cylinder (F.cylinder.prod F'.cylinder) .id :=
  F.cover.isParallel_cylinder_prod F'.cover

variable [FiniteDimensional ℝ V] [I.Boundaryless]

/-- **One-forms on a cylinder are paths of pairs.** -/
theorem isParallel_consForm (F : MetricBundle T V) : IsParallel (F.prod F.forms).cylinder
    F.cylinder.forms (consForm n V).toLinearEquiv.toLinearMap :=
  F.cover.isParallel_consForm

variable {F : MetricBundle T V} {a : ℝ × X → PiLp 2 fun _ : Fin (n + 1) => V} {p : ℝ × X}

/-- A one-form on the cylinder is smooth if it is a smooth path of pairs. -/
theorem isSmooth_forms_cylinder_iff : F.cylinder.forms.IsSmooth a ↔
    F.cylinder.IsSmooth (fun p => a p 0) ∧
      F.forms.cylinder.IsSmooth fun p => toLp 2 fun i => a p i.succ :=
  InstantonKnot.MetricBundle.isSmooth_forms_cylinder_iff (F := F.cover)

private theorem isParallel_consForm_symm (F : MetricBundle T V) : IsParallel F.cylinder.forms
    (F.cylinder.prod F.forms.cylinder) (consForm n V).symm.toLinearEquiv.toLinearMap :=
  ⟨F.isParallel_consForm.symm.turn, fun hk i q => ((F.isParallel_cylinder_prod F.forms).form hk i
    ((consForm n V).symm q)).trans (F.isParallel_consForm.symm.form hk i q)⟩

variable (ha : F.cylinder.forms.IsDiffAt a p)
include ha

theorem isDiffAt_forms_cylinder : F.cylinder.IsDiffAt (fun q => a q 0) p ∧
    F.forms.cylinder.IsDiffAt (fun q => toLp 2 fun j => a q j.succ) p :=
  isDiffAt_prod.1 (F.isParallel_consForm_symm.isDiffAt ha)

/-- The derivatives of the component in the direction of the line. -/
theorem deriv_forms_cylinder_left (i : Fin (n + 1)) :
    F.cylinder.forms.deriv i a p 0 = F.cylinder.deriv i (fun q => a q 0) p :=
  InstantonKnot.MetricBundle.deriv_forms_cylinder_left (F := F.cover) ha.lift i

/-- The derivatives of the components in the directions of the slices. -/
theorem deriv_forms_cylinder_right (i : Fin (n + 1)) (j : Fin n) :
    F.cylinder.forms.deriv i a p j.succ =
      F.forms.cylinder.deriv i (fun q => toLp 2 fun j => a q j.succ) p j :=
  InstantonKnot.MetricBundle.deriv_forms_cylinder_right (F := F.cover) ha.lift i j

/-- **The exterior derivative of a one-form** in the direction of the line. -/
theorem extDeriv_cylinder_zero (j : Fin n) : F.cylinder.extDeriv a 0 j.succ p =
    _root_.deriv (fun t => a (t, p.2) j.succ) p.1 - F.deriv j (fun x => a (p.1, x) 0) p.2 :=
  (InstantonKnot.MetricBundle.extDeriv_cylinder_zero (F := F.cover) ha.lift j).trans
    (congrArg (fun x => _root_.deriv (fun t => a (t, x) j.succ) p.1 - _) (proj_lift p.2))

/-- The exterior derivative of a one-form in the directions of the slices. -/
theorem extDeriv_cylinder_succ (i j : Fin n) : F.cylinder.extDeriv a i.succ j.succ p =
    F.extDeriv (fun x => toLp 2 fun j => a (p.1, x) j.succ) i j p.2 :=
  InstantonKnot.MetricBundle.extDeriv_cylinder_succ (F := F.cover) ha.lift i j

/-- **The divergence of a one-form.** -/
theorem divergence_cylinder : F.cylinder.divergence a p =
    _root_.deriv (fun t => a (t, p.2) 0) p.1 +
      F.divergence (fun x => toLp 2 fun j => a (p.1, x) j.succ) p.2 :=
  (InstantonKnot.MetricBundle.divergence_cylinder (F := F.cover) ha.lift).trans
    (congrArg (fun x => _root_.deriv (fun t => a (t, x) 0) p.1 + _) (proj_lift p.2))

end MetricBundle

end FurtherProofs.Orbifold
