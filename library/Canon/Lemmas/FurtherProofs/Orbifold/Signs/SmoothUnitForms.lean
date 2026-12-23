/-
Complex structures from smooth one-forms of length one, on the smooth pairs over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ComplexFields
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ComplexPath

/-!
# Smooth one-forms of length one

The product with a smooth one-form of length one is a smooth field of complex structures on the
pairs over a three-orbifold, which commutes with the symbol of the extended Hessian.  So it acts on
the smooth pairs, and the complex linear part of an extended Hessian differs from it by a term of
order zero.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.UnitForm.IsSmooth.isComplexField`: the field.
* `FurtherProofs.Orbifold.SliceDatum.UnitForm.IsSmooth.complexPart_apply`: complex linear parts
  on smooth pairs.
* `FurtherProofs.Orbifold.SliceDatum.UnitForm.IsSmooth.isBoundedTerm`: the terms of order zero.
-/

open scoped Manifold ContDiff Quaternion
open Module UniformSpace

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum.UnitForm.IsSmooth

/-- The complex linear part of an operator on a dense subspace. -/
private theorem complexPart_coe {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {J D H : End ℝ S} (hJ : ∀ u, J (J u) = -u) {P C β : Completion S →L[ℝ] Completion S}
    (hP : ∀ u : S, P u = J u) (hC : ∀ u : S, C u = (H (J u) - J (H u) : S))
    (hβ : ∀ u : S, β u = (D u - H u : S)) (u : S) :
    ((1 / 2 : ℝ) • (β - P ∘L β ∘L P - P ∘L C)) u =
      (((1 / 2 : ℝ) • (D u - J (D (J u))) - H u : S) : Completion S) := by
  have h1 : ((1 / 2 : ℝ) • (β - P ∘L β ∘L P - P ∘L C)) u =
    (1 / 2 : ℝ) • (β u - P (β (P u)) - P (C u)) := rfl
  rw [h1, hP, hβ, hβ, hC, hP, hP, ← Completion.coe_sub, ← Completion.coe_sub,
    ← Completion.coe_smul]
  refine congrArg _ ?_
  rw [map_sub, map_sub, hJ]
  module

set_option maxSynthPendingDepth 3

open InstantonKnot (IsBoundedTerm fieldForm hessianSymbol pairProduct)
open InstantonKnot.MetricBundle (trivial)
open InstantonKnot.QuaternionBundle (hessianSymbol_mem)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I} {v : N.UnitForm}
  (hv : v.IsSmooth)

include hv in
/-- **The product with a smooth one-form** is a field of complex structures which commutes with the
symbol of the extended Hessian. -/
theorem isComplexField : IsComplexField N.bundle.imaginaryPairs
    (fun i => (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i))
    fun x => -(pairProduct (v.toFun x)).toContinuousLinearMap where
  isSmooth w hw := by
    have h0 : (trivial N.frame.cover.cylinder ℝ).values.IsSmooth
        fun p => fieldForm (v.toFun (OrbifoldSpace.proj p.2)) := by
      have h1 : (trivial N.frame.cover ℝ).forms.IsSmooth (v.toFun ∘ OrbifoldSpace.proj) := hv
      rw [← InstantonKnot.MetricBundle.cylinder_trivial, InstantonKnot.MetricBundle.cylinder_values]
      exact (trivial N.frame.cover ℝ).isParallel_headForm.isSmooth h1.comp_snd
    have h1 := N.bundle.onCover.cylinder.isParallelPairing_imaginaryProduct.isSmooth h0
      (N.bundle.onCover.isParallel_imaginaryPair.symm.isSmooth hw.comp_snd)
    exact ((N.bundle.onCover.isParallel_imaginaryPair.isSmooth h1).slice 0).neg
  apply_apply x p := by
    simp [InstantonKnot.pairProduct_pairProduct (v.norm_eq_one x)]
  norm_apply x p := by
    refine (norm_neg (pairProduct (v.toFun x) p)).trans
      ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, InstantonKnot.inner_pairProduct,
      InstantonKnot.pairProduct_pairProduct (v.norm_eq_one x), inner_neg_right, neg_neg]
  symbol_apply i x p := by
    simp [InstantonKnot.pairProduct_hessianSymbol]

/-- The complex structure of the square integrable pairs. -/
theorem term_isComplexField : hv.isComplexField.term = v.product :=
  ContinuousLinearMap.ext fun x => Completion.induction_on x
    (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)) fun u =>
      (hv.isComplexField.term_coe u).trans (v.product_coe fun _ => rfl).symm

/-- The commutator with the extended Hessian on smooth pairs. -/
theorem commutator_apply (u : SmoothSection N.bundle.imaginaryPairs) :
    v.commutator u = ((N.bundle.isParallelSymbol_imaginaryPairs.operator
        (hv.isComplexField.sections u) - hv.isComplexField.sections
          (N.bundle.isParallelSymbol_imaginaryPairs.operator u) :
      SmoothSection N.bundle.imaginaryPairs) :
        Completion (SmoothSection N.bundle.imaginaryPairs)) := by
  rw [Completion.coe_sub, v.commutator_coe (u' := hv.isComplexField.sections u) fun _ => rfl,
    v.product_coe (u' := hv.isComplexField.sections
      (N.bundle.isParallelSymbol_imaginaryPairs.operator u)) fun _ => rfl]

theorem sections_sections (u : SmoothSection N.bundle.imaginaryPairs) :
    hv.isComplexField.sections (hv.isComplexField.sections u) = -u :=
  DFunLike.ext _ _ fun x => hv.isComplexField.apply_apply x (u x)

/-- **The complex linear part** of an operator of order one on smooth pairs. -/
theorem complexPart_apply {β : N.ZeroTerm} {D : End ℝ (SmoothSection N.bundle.imaginaryPairs)}
    (hβ : ∀ u : SmoothSection N.bundle.imaginaryPairs, β u =
      ((D u - N.bundle.isParallelSymbol_imaginaryPairs.operator u :
        SmoothSection N.bundle.imaginaryPairs) :
          Completion (SmoothSection N.bundle.imaginaryPairs)))
    (u : SmoothSection N.bundle.imaginaryPairs) : v.complexPart β u =
      (((1 / 2 : ℝ) • (D u - hv.isComplexField.sections (D (hv.isComplexField.sections u))) -
          N.bundle.isParallelSymbol_imaginaryPairs.operator u :
        SmoothSection N.bundle.imaginaryPairs) :
          Completion (SmoothSection N.bundle.imaginaryPairs)) :=
  complexPart_coe (J := hv.isComplexField.sections.toLinearEquiv.toLinearMap)
    hv.sections_sections (fun _ => v.product_coe fun _ => rfl) hv.commutator_apply hβ u

/-- **The terms of order zero** are bounded in every order: the complex structure, and twice the
difference of the extended Hessian and its complex linear part. -/
theorem isBoundedTerm {ι : Type*} [Fintype ι] {bas : Basis ι ℝ E}
    {T : End ℝ (SmoothSection N.bundle.imaginaryPairs)} {a b}
    (hT : N.bundle.imaginaryPairs.readings.IsDirac bas T a b) :
    IsBoundedTerm hT.solvableOperator hv.isComplexField.sections.toLinearMap ∧
      IsBoundedTerm hT.solvableOperator (N.bundle.isParallelSymbol_imaginaryPairs.operator +
        hv.isComplexField.sections.toLinearMap ∘ₗ
          N.bundle.isParallelSymbol_imaginaryPairs.operator ∘ₗ
            hv.isComplexField.sections.toLinearMap) := by
  obtain ⟨Z, hZ, h1⟩ := HasSymbol.isFieldTerm_commutator
    (K := hv.isComplexField.sections.toLinearMap)
    N.bundle.isParallelSymbol_imaginaryPairs.hasSymbol_operator hv.isComplexField.isSmooth
    (fun _ _ => rfl) hv.isComplexField.symbol_apply
  refine ⟨IsFieldTerm.isBoundedTerm hT ⟨_, hv.isComplexField.isSmooth, fun _ _ => rfl⟩,
    IsFieldTerm.isBoundedTerm hT ⟨_, hv.isComplexField.isSmooth.comp hZ, fun u x => ?_⟩⟩
  have h2 := hv.isComplexField.apply_apply x (N.bundle.isParallelSymbol_imaginaryPairs.operator u x)
  exact (add_comm _ _).trans ((sub_neg_eq_add _ _).symm.trans ((congrArg (_ - ·) h2.symm).trans
    ((map_sub (-(pairProduct (v.toFun x)).toContinuousLinearMap) _ _).symm.trans
      (congrArg (-(pairProduct (v.toFun x)).toContinuousLinearMap) (h1 u x)))))

end FurtherProofs.Orbifold.SliceDatum.UnitForm.IsSmooth
