/-
The curl of one-forms on a closed three-manifold as a symmetric operator.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Operator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Symbol

/-!
# The curl as an operator

The curl of the one-forms on a closed three-manifold with values in a bundle is a symmetric
operator.  Along a smooth path of one-forms it is smooth.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.curlOperator`: the curl on the smooth one-forms.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isSymmetric_curlOperator`: it is symmetric.
* `FurtherProofs.InstantonKnot.MetricBundle.isSmooth_curl_slice`: the curl along a path.
-/

open Module Manifold
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (V) in
/-- The symbol of the curl. -/
def curlSymbol (i : Fin 3) :
    (PiLp 2 fun _ : Fin 3 => V) →L[ℝ] PiLp 2 fun _ : Fin 3 => V :=
  (LinearMap.snd ℝ V (PiLp 2 fun _ : Fin 3 => V) ∘ₗ (WithLp.linearEquiv 2 ℝ _).toLinearMap ∘ₗ
    hessianMap i ∘ₗ (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ
      LinearMap.inr ℝ V _).toContinuousLinearMap

/-- The symbol of the curl is skew. -/
theorem inner_curlSymbol (i : Fin 3) (a b : PiLp 2 fun _ : Fin 3 => V) :
    ⟪curlSymbol V i a, b⟫ = -⟪a, curlSymbol V i b⟫ := by
  have h := inner_hessianMap i (WithLp.toLp 2 ((0 : V), a)) (WithLp.toLp 2 ((0 : V), b))
  simp only [WithLp.prod_inner_apply, inner_zero_left, inner_zero_right, zero_add] at h
  exact h

/-- The symbol of the curl as a map of the one-forms with values in one-forms. -/
theorem symbolMap_curlSymbol :
    (symbolMap (curlSymbol V)).toLinearMap = curlForm := by
  refine LinearMap.ext fun a => ?_
  ext j : 1
  rw [ContinuousLinearMap.coe_coe, symbolMap_apply, WithLp.ofLp_sum, Finset.sum_apply]
  show ∑ i, (hessianMap i (WithLp.toLp 2 ((0 : V), a i))).snd j = _
  simp only [hessianMap_snd, curlForm_apply, Fin.sum_univ_three]
  fin_cases j <;> simp [sub_eq_add_neg, add_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {T : MetricFrame I N 3}

namespace MetricBundle

private theorem isParallelSymbol_curlSymbol (F : MetricBundle T V) :
    IsParallelSymbol F.forms F.forms (curlSymbol V) :=
  isParallelSymbol_iff.2 (symbolMap_curlSymbol (V := V) ▸ F.isParallel_curlForm)

section Operator

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space N] [CompactSpace N]

/-- The curl on the smooth one-forms over a closed three-manifold. -/
def curlOperator (F : MetricBundle T V) : End ℝ (SmoothSection F.forms) :=
  F.isParallelSymbol_curlSymbol.operator

theorem curlOperator_apply (F : MetricBundle T V) (a : SmoothSection F.forms) (x : N) :
    F.curlOperator a x = F.curl a x := by
  rw [curl_eq, ← symbolMap_curlSymbol]
  rfl

/-- **The curl is symmetric.** -/
theorem isSymmetric_curlOperator (F : MetricBundle T V) : F.curlOperator.IsSymmetric :=
  F.isParallelSymbol_curlSymbol.isSymmetric_operator inner_curlSymbol

end Operator

variable [BoundarylessManifold I N]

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

end MetricBundle

end FurtherProofs.InstantonKnot
