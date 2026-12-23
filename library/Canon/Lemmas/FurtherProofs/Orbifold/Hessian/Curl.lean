/-
The curl of one-forms over a closed three-dimensional orbifold as a symmetric operator.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Curl
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Curl
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Operator

/-!
# The curl as an operator over orbifolds

The curl of the one-forms over a closed three-dimensional orbifold with values in a bundle is a
symmetric operator.  Along a smooth path of one-forms it is smooth.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.curlOperator`: the curl on the smooth one-forms.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isSymmetric_curlOperator`: it is symmetric.
* `FurtherProofs.Orbifold.MetricBundle.isSmooth_curl_slice`: the curl along a path.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open InstantonKnot (curlForm curlSymbol inner_curlSymbol symbolMap_curlSymbol)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] {T : MetricFrame I N 3}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem isParallelSymbol_curlSymbol (F : MetricBundle T V) :
    IsParallelSymbol F.forms F.forms (curlSymbol V) :=
  isParallelSymbol_iff.2 (symbolMap_curlSymbol (V := V) ▸ F.isParallel_curlForm)

section Operator

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [CompactSpace N]

/-- The curl on the smooth one-forms over a closed orbifold. -/
def curlOperator (F : MetricBundle T V) : End ℝ (SmoothSection F.forms) :=
  F.isParallelSymbol_curlSymbol.operator

theorem curlOperator_apply (F : MetricBundle T V) (a : SmoothSection F.forms) (x : N) :
    F.curlOperator a x = F.curl a x := by
  rw [curl_eq, ← symbolMap_curlSymbol]
  rfl

/-- **The curl is symmetric.** -/
theorem isSymmetric_curlOperator [T2Space N] (F : MetricBundle T V) : F.curlOperator.IsSymmetric :=
  F.isParallelSymbol_curlSymbol.isSymmetric_operator inner_curlSymbol

end Operator

variable [I.Boundaryless]

/-- **The curl along a smooth path of one-forms.** -/
theorem isSmooth_curl_slice {F : MetricBundle T V} {a : ℝ × N → PiLp 2 fun _ : Fin 3 => V}
    (ha : F.forms.cylinder.IsSmooth a) :
    F.forms.cylinder.IsSmooth fun p => F.curl (fun y => a (p.1, y)) p.2 := by
  have h1 := (isSmooth_forms_cylinder_iff.1 (isSmooth_gradient ha)).2
  have h2 : IsParallel F.forms.forms.cylinder F.forms.cylinder curlForm :=
    ⟨fun hk => F.isParallel_curlForm.turn hk, fun hk i b =>
      Fin.cases (map_zero curlForm).symm (fun i => F.isParallel_curlForm.form hk i b) i⟩
  convert h2.isSmooth h1 using 2 with p
  rw [curl_eq]
  congr 1
  ext i : 1
  exact (cylinder_deriv_succ (ha.isDiffAt p) i).symm

end FurtherProofs.Orbifold.MetricBundle
