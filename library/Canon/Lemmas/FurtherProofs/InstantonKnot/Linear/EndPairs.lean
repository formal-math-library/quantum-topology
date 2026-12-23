/-
The linearised equation of anti-self-duality on cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Symbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Extended
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndPairs.Core
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The deformation operator on cylindrical ends

On a cylindrical end of a four-manifold the one-forms with imaginary values, and also the values of
the deformation operator, are the pairs of a section and a one-form over the slices.  The symbol of
the operator is the identity in the direction of the time, and that of the extended Hessian in the
directions of the slices.

## Main definition

* `FurtherProofs.InstantonKnot.imaginaryPair`: one-forms as pairs.

## Main results

* `FurtherProofs.InstantonKnot.imaginaryPair_imaginarySymbol`: the symbol on the slices.
* `FurtherProofs.InstantonKnot.QuaternionBundle.End.isSliceBundle_imaginaryForms`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.End.isSliceBundle_imaginaryValues`: the bundles on
  an end.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- One-forms on a cylinder with imaginary values are pairs over the slices. -/
def imaginaryPair : ImaginaryForm 4 ≃ₗᵢ[ℝ] pairsIn imaginary (valuesIn 3 imaginary) where
  toFun a := ⟨(consForm 3 ℍ[ℝ]).symm (toForm a), a.2 0, fun i => a.2 i.succ⟩
  invFun q := ⟨consForm 3 ℍ[ℝ] q.1, Fin.cases q.2.1 q.2.2⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)
  left_inv _ := Subtype.ext ((consForm 3 ℍ[ℝ]).apply_symm_apply _)
  right_inv _ := Subtype.ext ((consForm 3 ℍ[ℝ]).symm_apply_apply _)
  norm_map' a := (consForm 3 ℍ[ℝ]).symm.norm_map (toForm a)

/-- The symbol of the deformation operator in the direction of the time. -/
@[simp]
theorem imaginarySymbol_zero (a : ImaginaryForm 4) : imaginarySymbol 0 a = a := by
  refine toForm.injective (PiLp.ext fun i => ?_)
  rw [toForm_imaginarySymbol, valueSymbol_apply]
  fin_cases i <;> simp [symbolMatrix, Fin.sum_univ_four]

/-- **The symbol of the deformation operator in the directions of the slices** is that of the
extended Hessian. -/
theorem imaginaryPair_imaginarySymbol (i : Fin 3) (a : ImaginaryForm 4) :
    imaginaryPair (imaginarySymbol i.succ a) =
      (hessianSymbol ℍ[ℝ] i).restrict (QuaternionBundle.hessianSymbol_mem i) (imaginaryPair a) := by
  have h (j : Fin 4) : toForm (imaginarySymbol i.succ a) j =
      ∑ l, symbolMatrix i.succ j l • toForm a l := by
    rw [toForm_imaginarySymbol, valueSymbol_apply]
  refine Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun j => ?_)))
  · refine (h 0).trans ?_
    show _ = toForm a i.succ
    fin_cases i <;> simp [symbolMatrix, Fin.sum_univ_four]
  · refine (h j.succ).trans ?_
    show _ = if j = i then -toForm a 0 else if j = i + 1 then -toForm a (i + 2).succ else
      toForm a (i + 1).succ
    fin_cases i <;> fin_cases j <;> simp [symbolMatrix, Fin.sum_univ_four]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

section Cylinder

variable [BoundarylessManifold I M] {T : MetricFrame I M 3} (F : QuaternionBundle T)

/-- One-forms with imaginary values on a cylinder are pairs over the slices. -/
theorem QuaternionBundle.isParallel_imaginaryPair :
    IsParallel F.cylinder.imaginaryForms F.imaginaryPairs.cylinder
      imaginaryPair.toLinearEquiv.toLinearMap where
  turn {k p} hk a := Subtype.ext (F.isParallel_consForm.symm.turn hk (toForm a))
  form {k p} hk i a := Subtype.ext (by
    refine Eq.trans ?_ (F.isParallel_consForm.symm.form hk i (toForm a))
    exact Fin.cases rfl (fun _ => rfl) i)

/-- So are the values of the deformation operator. -/
theorem QuaternionBundle.isParallel_imaginaryPair_values :
    IsParallel F.cylinder.imaginaryValues F.imaginaryPairs.cylinder
      imaginaryPair.toLinearEquiv.toLinearMap where
  turn {k p} hk a :=
    (F.isParallel_imaginaryPair.turn hk a).trans <| congrArg imaginaryPair <| by
      simpa using
        ((isParallelSymbol_imaginarySymbol (F := F.cylinder)).isParallel_zero.turn hk a).symm
  form {k p} hk i a :=
    (F.isParallel_imaginaryPair.form hk i a).trans <| congrArg imaginaryPair <| by
      simpa using
        ((isParallelSymbol_imaginarySymbol (F := F.cylinder)).isParallel_zero.form hk i a).symm

end Cylinder

variable {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {F : QuaternionBundle T}

/-- **The one-forms on an end** are pairs over the slices. -/
theorem QuaternionBundle.End.isSliceBundle_imaginaryForms (e : F.End J) :
    e.toEnd.IsSliceBundle F.imaginaryForms e.bundle.imaginaryPairs imaginaryPair :=
  ⟨e.bundle.cylinder.imaginaryForms, e.isIdentification.forms.restrict _ _,
    e.bundle.isParallel_imaginaryPair⟩

/-- **The values of the deformation operator on an end** are pairs over the slices. -/
theorem QuaternionBundle.End.isSliceBundle_imaginaryValues (e : F.End J) :
    e.toEnd.IsSliceBundle F.imaginaryValues e.bundle.imaginaryPairs imaginaryPair :=
  ⟨e.bundle.cylinder.imaginaryValues, e.isIdentification.values.restrict _ _,
    e.bundle.isParallel_imaginaryPair_values⟩

end FurtherProofs.InstantonKnot
