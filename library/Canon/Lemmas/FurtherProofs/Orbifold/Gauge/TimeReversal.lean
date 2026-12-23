/-
Sections over the cylinder of an orbifold with reversed time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TimeReversal
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SliceHessian

/-!
# Reversed time over orbifolds

The reflection of the line acts on the sections over the cylinder of an orbifold.  It changes the
sign of the derivative in the direction of the line and keeps the sizes of all covariant
derivatives.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.cylinder_deriv_zero_comp_neg`: the derivative in the
  direction of the line.
* `FurtherProofs.Orbifold.MetricBundle.orderSize_forms_comp_neg`: the sizes.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V}

/-- Sections with reversed time are smooth. -/
theorem IsSmooth.comp_neg {f : ℝ × N → V} (hf : F.cylinder.IsSmooth f) :
    F.cylinder.IsSmooth fun p => f (-p.1, p.2) := InstantonKnot.MetricBundle.IsSmooth.comp_neg hf

/-- **The derivative in the direction of the line** changes its sign. -/
theorem cylinder_deriv_zero_comp_neg {f : ℝ × N → V} (hf : F.cylinder.IsSmooth f) (p : ℝ × N) :
    F.cylinder.deriv 0 (fun p => f (-p.1, p.2)) p = -F.cylinder.deriv 0 f (-p.1, p.2) := by
  rw [cylinder_deriv_zero (hf.comp_neg.isDiffAt p), cylinder_deriv_zero (hf.isDiffAt _)]
  exact deriv_comp_neg (fun t => f (t, p.2)) p.1

variable [FiniteDimensional ℝ V] {f : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => V}

/-- One-forms with reversed time are smooth. -/
theorem isSmooth_forms_comp_neg [I.Boundaryless] (hf : F.cylinder.forms.IsSmooth f) :
    F.cylinder.forms.IsSmooth fun p => f (-p.1, p.2) :=
  have h := isSmooth_forms_cylinder_iff.1 hf
  isSmooth_forms_cylinder_iff.2 ⟨h.1.comp_neg, h.2.comp_neg⟩

/-- **The sizes of the covariant derivatives** of one-forms, whose components in the direction of
the line are kept. -/
theorem orderSize_forms_comp_neg [I.Boundaryless] (hf : F.cylinder.forms.IsSmooth f) (m : ℕ)
    (p : ℝ × N) : F.cylinder.forms.orderSize m (fun p => f (-p.1, p.2)) p =
      F.cylinder.forms.orderSize m f (-p.1, p.2) := by
  rw [(isSmooth_forms_comp_neg hf).orderSize_eq, hf.orderSize_eq]
  exact InstantonKnot.MetricBundle.orderSize_forms_comp_neg (F := F.cover) hf m _

end FurtherProofs.Orbifold.MetricBundle
