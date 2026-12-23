/-
One-forms on an end as pairs over the slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Symbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndBundle

/-!
# One-forms on an end as pairs over the slices

* `FurtherProofs.InstantonKnot.consForm_symm_valueSymbol`: the symbol of the deformation operator
  on the slices is that of the extended Hessian.
* `FurtherProofs.InstantonKnot.MetricFrame.End.isSliceBundle_forms`,
  `FurtherProofs.InstantonKnot.MetricFrame.End.isSliceBundle_values`: the bundles.
-/

open scoped ContDiff

namespace FurtherProofs.InstantonKnot

section Values

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']

variable [FiniteDimensional ℝ V]

/-- **The symbol on the slices** is that of the extended Hessian. -/
theorem consForm_symm_valueSymbol (i : Fin 3) (a : PiLp 2 fun _ : Fin 4 => V) :
    (consForm 3 V).symm (valueSymbol V i.succ a) = hessianSymbol V i ((consForm 3 V).symm a) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun j => ?_))
  · refine (valueSymbol_apply i.succ a 0).trans ?_
    show _ = a i.succ
    fin_cases i <;> simp [symbolMatrix, Fin.sum_univ_four]
  · refine (valueSymbol_apply i.succ a j.succ).trans ?_
    show _ = if j = i then -a 0 else if j = i + 1 then -a (i + 2).succ else a (i + 1).succ
    fin_cases i <;> fin_cases j <;> simp [symbolMatrix, Fin.sum_univ_four]

end Values

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']

/-- **The one-forms on an end** are pairs over the slices. -/
theorem MetricFrame.End.isSliceBundle_forms {n : ℕ} {T : MetricFrame I M (n + 1)} (e : T.End J)
    {F : MetricBundle T V} {F₁ : MetricBundle e.frame V}
    (h : F₁.cylinder.IsIdentification F e.map) :
    e.IsSliceBundle F.forms (F₁.prod F₁.forms) (consForm n V).symm :=
  ⟨F₁.cylinder.forms, h.forms, F₁.isParallel_consForm.symm⟩

variable {T : MetricFrame I M 4}

/-- **The values of the deformation operator on an end** are pairs over the slices. -/
theorem MetricFrame.End.isSliceBundle_values (e : T.End J) {F : MetricBundle T V}
    {F₁ : MetricBundle e.frame V} (h : F₁.cylinder.IsIdentification F e.map) :
    e.IsSliceBundle F.values (F₁.prod F₁.forms) (consForm 3 V).symm :=
  ⟨F₁.cylinder.values, h.values, F₁.cylinder_values ▸ F₁.isParallel_consForm.symm⟩

end FurtherProofs.InstantonKnot
