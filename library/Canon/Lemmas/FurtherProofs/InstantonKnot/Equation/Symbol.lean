/-
The deformation operator and the bracket on one-forms with imaginary values.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryForms

/-!
# The deformation operator on imaginary forms

On a four-manifold the deformation operator carries one-forms with imaginary values to pairs of an
imaginary section and an imaginary self-dual form.  Its symbol is parallel and of Dirac type, and
the bracket of two one-forms is parallel.

## Main definitions

* `FurtherProofs.InstantonKnot.imaginarySymbol`: the symbol.
* `FurtherProofs.InstantonKnot.imaginaryBracket`: the bracket.
* `FurtherProofs.InstantonKnot.QuaternionBundle.imaginaryValues`: the bundle of the pairs.

## Main results

* `FurtherProofs.InstantonKnot.isDiracSymbol_imaginarySymbol`: the symbol is of Dirac type.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isParallelSymbol_imaginarySymbol`: it is parallel.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold
open FurtherProofs.PropertyP (formBracket FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The symbol of the deformation operator on one-forms with imaginary values. -/
def imaginarySymbol (k : Fin 4) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 :=
  imaginaryPart ∘L valueSymbol ℍ[ℝ] k ∘L toForm.toContinuousLinearMap

theorem toForm_imaginarySymbol (k : Fin 4) (a : ImaginaryForm 4) :
    toForm (imaginarySymbol k a) = valueSymbol ℍ[ℝ] k (toForm a) :=
  toForm_imaginaryPart fun i => by
    rw [valueSymbol_quaternion]
    exact PropertyP.deformationSymbol_mem_imaginaryForms k (a := toForm a) a.2 i

/-- **The symbol is of Dirac type.** -/
theorem isDiracSymbol_imaginarySymbol : PropertyP.IsDiracSymbol imaginarySymbol where
  inner_add_inner i j p q := by
    simp only [← toForm.inner_map_map, toForm_imaginarySymbol]
    exact isDiracSymbol_valueSymbol.inner_add_inner i j _ _
  surjective i := LinearMap.surjective_of_injective (f := (imaginarySymbol i).toLinearMap) <|
    (injective_iff_map_eq_zero _).2 fun a ha => by
      have h := isDiracSymbol_valueSymbol.inner_map_map i (toForm a) (toForm a)
      rw [← toForm_imaginarySymbol, show imaginarySymbol i a = 0 from ha, map_zero,
        inner_zero_left, toForm.inner_map_map] at h
      exact inner_self_eq_zero.1 h.symm

/-- The bracket of one-forms with imaginary values: the contraction and the self-dual part. -/
def imaginaryBracket : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 :=
  ContinuousLinearMap.compL ℝ _ _ _ imaginaryPart ∘L
    formBracket.bilinearComp toForm.toContinuousLinearMap toForm.toContinuousLinearMap

theorem toForm_imaginaryBracket (a b : ImaginaryForm 4) :
    toForm (imaginaryBracket a b) = formBracket (toForm a) (toForm b) :=
  toForm_imaginaryPart (PropertyP.formBracket_mem_imaginaryForms _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The sections of a tensor product with values in a subbundle. -/
theorem MetricBundle.IsInvariant.tensor {n m : ℕ} {T : MetricFrame I M n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {V₀ : Submodule ℝ V}
    {F : MetricBundle T V} (h : F.IsInvariant V₀) (Q : MatrixBundle T m) :
    (F.tensor Q).IsInvariant (valuesIn m V₀) where
  turn_mem k x a ha i := by
    show ∑ j, Q.turn k x i j • F.turn k x (a j) ∈ V₀
    exact sum_mem fun j _ => V₀.smul_mem _ (h.turn_mem k x (ha j))
  form_mem k i x _ ha j := sub_mem (h.form_mem k i x (ha j))
    (sum_mem fun m _ => V₀.smul_mem _ (ha m))

namespace QuaternionBundle

variable {T : MetricFrame I M 4}

/-- The bundle of the pairs of an imaginary section and an imaginary self-dual form. -/
def imaginaryValues (F : QuaternionBundle T) : MetricBundle T (ImaginaryForm 4) :=
  MetricBundle.restrict (F.isInvariant_imaginary.tensor T.values)

variable {F : QuaternionBundle T}

/-- The inclusion of the pairs with imaginary values is parallel. -/
theorem isParallel_toForm_values :
    IsParallel F.imaginaryValues F.values (toForm (n := 4)).toLinearMap :=
  MetricBundle.isParallel_subtype (F.isInvariant_imaginary.tensor T.values)

/-- **The symbol is parallel.** -/
theorem isParallelSymbol_imaginarySymbol :
    IsParallelSymbol F.imaginaryForms F.imaginaryValues imaginarySymbol where
  turn {k x} hk i p := toForm.injective <| by
    refine (isParallel_toForm_values.turn hk _).symm.trans ?_
    have h := (isParallel_toForm (F := F)).turn hk p
    simp only [LinearIsometry.coe_toLinearMap] at h ⊢
    rw [toForm_imaginarySymbol, F.isParallelSymbol_valueSymbol.turn hk, map_sum]
    simp only [map_smul, toForm_imaginarySymbol, h]
  form {k x} hk i j p := toForm.injective <| by
    refine (isParallel_toForm_values.form hk i _).symm.trans ?_
    have h := (isParallel_toForm (F := F)).form hk i p
    simp only [LinearIsometry.coe_toLinearMap] at h ⊢
    rw [toForm_imaginarySymbol, F.isParallelSymbol_valueSymbol.form hk, map_sub, map_sum]
    simp only [map_smul, toForm_imaginarySymbol, h]

end QuaternionBundle

end FurtherProofs.InstantonKnot
