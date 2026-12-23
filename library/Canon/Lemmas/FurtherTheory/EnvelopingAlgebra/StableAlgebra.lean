import Canon.InfinityCat.PresentablyStableMonoidal
import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionColimits
import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Binary
import Canon.Lemmas.InfinityCat.MonoidalProductOfSymmetric
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# The monoidal infinity-category underlying a presentably stable symmetric monoidal one

For a presentably stable symmetric monoidal infinity-category `q` the underlying monoidal
infinity-category over `N(Δᵒᵖ)` is presentable and stable, and its tensor product preserves small
colimits in each variable.

## Main results

* `FurtherTheory.StableAlgebra.isPresentable`, `FurtherTheory.StableAlgebra.isStableCategory`
* `FurtherTheory.StableAlgebra.preservesColimitsInEachVariable`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat

namespace FurtherTheory.StableAlgebra

variable {C : SSet.{w + 1}} {q : C ⟶ NFin} {hq : IsSymmetricMonoidal q}
  (h : SymmetricMonoidalInfinityCategory.IsPresentablyStableSymmetricMonoidal.{w} ⟨C, q, hq⟩)

include h

/-- The two underlying infinity-categories are equivalent. -/
theorem isEquivalence_associativeUnderlying :
    InfinityCat.IsEquivalence (associativeUnderlying q) := by
  have := h.2.quasicategory
  have := isIso_associativeUnderlying q
  have := (isDeltaMonoidal_associativeMonoidal q).isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{w + 1}
  have := quasicategory_fibre (associativeMonoidal q) (NDelta.corolla.{w + 1} 1)
  exact isEquivalence_of_isIso _

/-- The underlying infinity-category is presentable. -/
theorem isPresentable :
    ∃ _ : Quasicategory (deltaUnderlying 1 (associativeMonoidal q) : SSet.{w + 1}),
      InfinityCat.IsPresentable.{w} (deltaUnderlying 1 (associativeMonoidal q) : SSet.{w + 1}) := by
  obtain ⟨_, _, -⟩ := id (isEquivalence_associativeUnderlying h)
  exact ⟨inferInstance, (isEquivalence_associativeUnderlying h).isPresentable_iff.2 h.1.1.2⟩

/-- The underlying infinity-category is stable. -/
theorem isStableCategory :
    SSet.IsStableCategory (deltaUnderlying 1 (associativeMonoidal q) : SSet.{w + 1}) := by
  obtain ⟨_, _, e, h₁, h₂⟩ := id (isEquivalence_associativeUnderlying h)
  exact isStableCategory_of_isEquivalence ⟨inferInstance, inferInstance, _, h₂.symm, h₁.symm⟩ h.2

/-- The tensor product preserves small colimits in each variable. -/
theorem preservesColimitsInEachVariable
    {T : (deltaUnderlying 1 (associativeMonoidal q) : SSet.{w + 1}) ⊗
        (deltaUnderlying 1 (associativeMonoidal q) : SSet.{w + 1}) ⟶
      deltaUnderlying 1 (associativeMonoidal q)}
    (hT : IsMonoidalProduct (associativeMonoidal q) T) : PreservesColimitsInEachVariable.{w} T := by
  have := isIso_associativeUnderlying q
  have hα := isEquivalence_associativeUnderlying h
  obtain ⟨_, _, -⟩ := id hα
  obtain ⟨T₀, hT₀⟩ := FoundationalLemmas.exists_isTensorProduct ⟨_, q, hq⟩
  have e := (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_of_isMonoidalProduct hT
    hT₀.isMonoidalProduct).comp_right (associativeUnderlying q)
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at e
  exact ModuleAlong.preservesColimitsInEachVariable_of_comp hα hα.preservesSmallColimits
    hα.preservesSmallColimits (h.1.2 T₀ hT₀) e

end FurtherTheory.StableAlgebra
