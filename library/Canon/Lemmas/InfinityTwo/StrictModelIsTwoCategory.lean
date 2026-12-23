import Canon.Lemmas.InfinityTwo.CoreCompleteness
import Canon.Lemmas.InfinityTwo.CoreRows
import Canon.Lemmas.InfinityTwo.StrictSegal

/-!
# Strict models are (∞,2)-categories

The Segal condition and completeness of a strict model, which are trivial fibrations, give those in
the definition of an (∞,2)-category.

## Main results

* `AdditionalLemmas.InfinityTwo.IsStrictModel.isCompleteSegalSpace`
* `AdditionalLemmas.InfinityTwo.IsStrictModel.isInfinityTwoCategory`
-/

universe u

open CategoryTheory Opposite Simplicial HigherFusion HigherCat Checks.FunctorSpace

namespace AdditionalLemmas.InfinityTwo

variable {H : SimplicialObject SSet.{u}}

/-- The simplicial space of the cores of a strict model is a complete Segal space. -/
theorem IsStrictModel.isCompleteSegalSpace (hH : IsStrictModel H) :
    IsCompleteSegalSpace (coreObject H) := by
  have hX := hH.hasFibrantRestrictions
  have hS : IsSegalSpace (coreObject H) := isSegalSpace_of_rlp hX
    (fun d => have := hH.quasicategory d; InfinityCat.kanComplex_core_of_innerHorns _)
    fun p => hH.rlp_res_coreObject _ (hH.segal p)
  exact (isCompleteSegalSpace_iff_rlp hX hS).2 (hH.rlp_res_coreObject _ hH.complete)

/-- **A strict model is an (∞,2)-category.** -/
theorem IsStrictModel.isInfinityTwoCategory (hH : IsStrictModel H) : H.IsInfinityTwoCategory where
  quasicategory := hH.quasicategory
  kanComplex_zero := hH.kanComplex_zero
  segal n₁ n₂ := by
    have h : SimplexCategory.mkHom (⟨Fin.natAdd n₁, fun _ _ h => Nat.add_le_add_left h _⟩ :
        Fin (n₂ + 1) →o Fin (n₁ + n₂ + 1)) = SimplexCategory.subinterval n₁ n₂ le_rfl := by
      ext t
      exact Nat.add_comm _ _
    rw [h]
    exact hH.segal_comma n₁ n₂
  complete := (isCompleteSegalSpace_coreObject_iff hH.quasicategory hH.kanComplex_zero
    hH.isCompleteSegalSpace.1).1 hH.isCompleteSegalSpace

end AdditionalLemmas.InfinityTwo
