/-
Products of sections and one-forms over orbifolds, and their divergence.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Divergence
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Torsion

/-!
# The divergence of products over orbifolds

The Leibniz rule for the divergence of the product of a function and a one-form, and for the vector
field of the inner products of a section with the components of a one-form.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.divergence_smul`,
  `FurtherProofs.Orbifold.MetricBundle.divergence_innerForm`: the Leibniz rules.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open InstantonKnot (innerForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {x : X}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (F : MetricBundle T V) {a : X → PiLp 2 fun _ : Fin n => V}

/-- The Leibniz rule. -/
theorem divergence_smul {φ : X → ℝ} (hφ : IsDiffFunctionAt I φ x) (ha : F.forms.IsDiffAt a x) :
    F.divergence (fun y => φ y • a y) x =
      φ x • F.divergence a x + ∑ i, T.frameDeriv i φ x • a x i := by
  simp only [divergence, deriv_smul hφ ha, PiLp.add_apply, PiLp.smul_apply, Finset.sum_add_distrib,
    Finset.smul_sum]
  exact add_comm _ _

/-- The inner product of a section and a one-form. -/
theorem isParallelPairing_innerForm :
    IsParallelPairing F F.forms (trivial T ℝ).forms (innerForm n V) :=
  F.cover.isParallelPairing_innerForm

/-- The divergence of the inner product of a section and a one-form. -/
theorem divergence_innerForm {f : X → V} (hf : F.IsDiffAt f x) (ha : F.forms.IsDiffAt a x) :
    (trivial T ℝ).divergence (fun y => innerForm n V (f y) (a y)) x =
      ∑ i, ⟪F.deriv i f x, a x i⟫ + ⟪f x, F.divergence a x⟫ := by
  simp only [divergence, F.isParallelPairing_innerForm.deriv hf ha, inner_sum,
    ← Finset.sum_add_distrib]
  rfl

end FurtherProofs.Orbifold.MetricBundle
