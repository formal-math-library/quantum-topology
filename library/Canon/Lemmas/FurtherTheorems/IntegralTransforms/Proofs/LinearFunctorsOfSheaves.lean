import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Presentable
import Canon.Lemmas.InfinityCat.Stable.IdempotentCompleteStable
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.ProductTransform

/-!
# Linear functors between sheaves on perfect stacks

For perfect stacks `X` and `X'` over the ground ring the linear functors from sheaves on `X` to
sheaves on `X'` that preserve colimits are equivalent to sheaves on the product.  So they form a
presentable infinity-category in which idempotents split.  The values at a generating family of
objects detect whether a transformation of linear functors is invertible.

## Main results

* `FurtherTheorems.IntegralTransforms.isPresentable_linearFunctors`
* `FurtherTheorems.IntegralTransforms.isIdempotentComplete_linearFunctors`
* `FurtherTheorems.IntegralTransforms.isInvertibleEdge_of_generating_values`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat DerivedGeometry
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open DerivedGeometry.Prestack leftModuleOfFunctor

namespace FurtherTheorems.IntegralTransforms

variable {k : Type u} [CommRing k]

section Equivalent

variable {X X' : Prestack k} (hX : IsPerfectQC X) (hX' : IsPerfectQC X')

include hX hX'

/-- Sheaves on the product are equivalent to the linear functors. -/
theorem exists_isEquivalence_linearFunctors :
    ∃ Φ : (QC (fibreProduct (toPoint X) (toPoint X')) : SSet.{u + 1}) ⟶
        cocontinuousLinearFunctors.{u} (associativeMonoidal (qcProj (point k)))
          (toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback (toPoint X)))
          (toAlgebra (associativeMonoidal (qcProj X')) (qcMonoidalPullback (toPoint X'))),
      InfinityCat.IsEquivalence Φ := by
  obtain ⟨Φ, hΦ⟩ := exists_isIntegralTransform_product hX hX'
  have := isIso_associativeUnderlying (qcProj (fibreProduct (toPoint X) (toPoint X')))
  have : Quasicategory (QC (fibreProduct (toPoint X) (toPoint X')) : SSet.{u + 1}) :=
    (qc_stable_cocomplete (isCoCartesianFamily_simplicialModuleFamilyProj k) _).1.quasicategory
  exact ⟨_, (isEquivalence_of_isIso (inv (associativeUnderlying (qcProj _)))).comp
    (isEquivalence_of_isIntegralTransform_product hX hX' hΦ)⟩

/-- **The linear functors that preserve colimits form a presentable infinity-category.** -/
theorem isPresentable_linearFunctors :
    SSet.IsPresentable.{u} (cocontinuousLinearFunctors.{u} (associativeMonoidal (qcProj (point k)))
      (toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback (toPoint X)))
      (toAlgebra (associativeMonoidal (qcProj X')) (qcMonoidalPullback (toPoint X'))) :
        SSet.{u + 1}) := by
  obtain ⟨Φ, hΦ⟩ := exists_isEquivalence_linearFunctors hX hX'
  have := hΦ.1
  have := hΦ.2.1
  exact (hΦ.isPresentable_iff.1 (isPerfectQC_fibreProduct hX (point.isPerfectQC k
    isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj) hX'
      _ _).compact.1.isPresentable).sset

/-- **Idempotents split in the homotopy category of these linear functors.** -/
theorem isIdempotentComplete_linearFunctors :
    IsIdempotentComplete (hoFunctor.obj (cocontinuousLinearFunctors.{u}
      (associativeMonoidal (qcProj (point k)))
      (toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback (toPoint X)))
      (toAlgebra (associativeMonoidal (qcProj X')) (qcMonoidalPullback (toPoint X'))) :
        SSet.{u + 1})) := by
  obtain ⟨Φ, hΦ⟩ := exists_isEquivalence_linearFunctors hX hX'
  obtain ⟨hst, hco, -⟩ := qc_stable_cocomplete (isCoCartesianFamily_simplicialModuleFamilyProj k)
    (fibreProduct (toPoint X) (toPoint X'))
  have := isEquivalence_hoFunctor_map hΦ
  exact (Idempotents.isIdempotentComplete_iff_of_equivalence
    (hoFunctor.map Φ).toFunctor.asEquivalence).1 (isIdempotentComplete_of_stable.{u, u + 1} hst hco)

end Equivalent

section Generators

/-- **Generators detect invertible transformations** of linear functors that preserve colimits. -/
theorem isInvertibleEdge_of_generating_values {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
    {s : N ⟶ A} {κ : Type*} {v : κ → (tensoredUnderlying p r : SSet.{u}) _⦋0⦌}
    (hM : IsLeftTensored p r) (hN : IsLeftTensored p s)
    (hv : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n)) (Set.range v))
    {a b : (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) _⦋0⦌} (f : Edge a b)
    (hf : ∀ i, IsInvertibleEdge (f.map (cocontinuousLinearFunctorsUnderlying.{w} p r s ≫
      SSet.evalAt (tensoredUnderlying p s : SSet.{u}) (v i)))) : IsInvertibleEdge f :=
  isInvertibleEdge_cocontinuousLinearFunctors_of_generators hM hN hv f
    (Set.forall_mem_range.2 hf)

end Generators

end FurtherTheorems.IntegralTransforms
