/-
The values of the deformation operator on a cylinder over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Values

/-!
# The operator of the divergence and the self-dual part over orbifolds

The operator `(d*, d⁺)` carries a one-form on an orbifold of dimension four to a pair of a section
and a self-dual form.  On a cylinder such pairs are one-forms again, by contraction with the
direction of the line.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.sum_valueSymbol_deriv_zero`,
  `FurtherProofs.Orbifold.MetricBundle.sum_valueSymbol_deriv_succ`: the operator in terms of the
  divergence and the exterior derivative.
* `FurtherProofs.Orbifold.MetricBundle.cylinder_values`: the values on a cylinder.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open InstantonKnot (valueSymbol)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

section Operator

variable {T : MetricFrame I X 4} (F : MetricBundle T V) (a : X → PiLp 2 fun _ : Fin 4 => V) (x : X)

/-- The first part of the operator is the divergence. -/
theorem sum_valueSymbol_deriv_zero :
    (∑ k, valueSymbol V k (F.forms.deriv k a x)) 0 = F.divergence a x :=
  F.cover.sum_valueSymbol_deriv_zero (a ∘ proj) (lift x)

/-- The second part of the operator is the self-dual part of the exterior derivative. -/
theorem sum_valueSymbol_deriv_succ (i : Fin 3) :
    (∑ k, valueSymbol V k (F.forms.deriv k a x)) i.succ =
      F.extDeriv a 0 i.succ x + F.extDeriv a (i + 1).succ (i + 2).succ x :=
  F.cover.sum_valueSymbol_deriv_succ (a ∘ proj) (lift x) i

end Operator

variable [I.Boundaryless] {T : MetricFrame I X 3}

/-- **The values on a cylinder are one-forms.** -/
theorem cylinder_values (F : MetricBundle T V) : F.cylinder.values = F.cylinder.forms := by
  have h : F.cylinder.values.cover = F.cylinder.forms.cover := F.cover.cylinder_values
  generalize F.cylinder.values = G at h
  generalize F.cylinder.forms = G' at h
  cases G
  cases G'
  cases h
  rfl

end FurtherProofs.Orbifold.MetricBundle
