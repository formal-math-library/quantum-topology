/-
The exterior derivative and the divergence of one-forms over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gradient

/-!
# Exterior derivative and divergence over orbifolds

The covariant derivative of a one-form with values in a bundle is made with the Levi-Civita
connection.  This has no torsion, so the exterior derivative is the antisymmetric part, and the
divergence is the trace.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.extDeriv`: the exterior covariant derivative.
* `FurtherProofs.Orbifold.MetricBundle.divergence`: the divergence.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.isSmooth_gradient`: the covariant derivative of a smooth
  section is a smooth one-form.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {f : X → V}

/-- The covariant derivative of a smooth section is a smooth one-form. -/
theorem isSmooth_gradient [I.Boundaryless] (hf : F.IsSmooth f) :
    F.forms.IsSmooth (F.gradient f) := by
  rw [IsSmooth, hf.gradient_comp_proj]
  exact InstantonKnot.MetricBundle.isSmooth_gradient hf

variable (F)

/-- The exterior covariant derivative of a one-form. -/
def extDeriv (a : X → PiLp 2 fun _ : Fin n => V) (i j : Fin n) (x : X) : V :=
  F.forms.deriv i a x j - F.forms.deriv j a x i

/-- The divergence of a one-form. -/
def divergence (a : X → PiLp 2 fun _ : Fin n => V) (x : X) : V := ∑ i, F.forms.deriv i a x i

variable {F} {a : X → PiLp 2 fun _ : Fin n => V}

/-- The exterior derivative on the manifold over the orbifold. -/
theorem extDeriv_comp_proj [I.Boundaryless] (ha : F.forms.IsSmooth a) (i j : Fin n) :
    F.extDeriv a i j ∘ proj = F.cover.extDeriv (a ∘ proj) i j :=
  funext fun y => congrArg₂ (fun p q : PiLp 2 fun _ : Fin n => V => p j - q i)
    (congrFun (ha.deriv_comp_proj i) y) (congrFun (ha.deriv_comp_proj j) y)

/-- The divergence on the manifold over the orbifold. -/
theorem divergence_comp_proj [I.Boundaryless] (ha : F.forms.IsSmooth a) :
    F.divergence a ∘ proj = F.cover.divergence (a ∘ proj) :=
  funext fun y => Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    congrArg (fun p : PiLp 2 fun _ : Fin n => V => p i) (congrFun (ha.deriv_comp_proj i) y)

end FurtherProofs.Orbifold.MetricBundle
