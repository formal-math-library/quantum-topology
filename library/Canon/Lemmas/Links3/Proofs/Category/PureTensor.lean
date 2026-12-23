/-
Continuous linear functors as a Deligne–Kelly product.
-/
import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Existence

/-!
# The model of the Deligne–Kelly product

The proofs construct the Deligne–Kelly product of two locally presentable linear categories `C` and
`D` as the category of the continuous linear functors `ℬᵒᵖ ⥤ C`, for a small dense subcategory `ℬ`
of `D`.  With its pure tensors it has the official universal property.
-/

open CategoryTheory Limits Canon.ContinuousLinear

universe u

namespace Published3.Links.PureTensor

variable (k : Type u) [Field k]
  {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C] [IsLocallyPresentable.{u} C]
  [HasColimitsOfSize.{u, u} C]
  {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D] [HasColimitsOfSize.{u, u} D]
  {ℬ : Type u} [SmallCategory ℬ] (j : ℬ ⥤ D) [j.Full] [j.Faithful] [j.IsDense]
  [(property k j (C := C)).ι.IsRightAdjoint]

/-- **The pure tensors are universal**: the category of continuous linear functors, with its pure
tensors, is a Deligne–Kelly product of `C` and `D`. -/
theorem isDeligneKellyProduct_pureTensor {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (hj : ∀ b, IsCardinalPresentable (j.obj b) κ) :
    PrTensor.IsDeligneKellyProduct k (P := Product k j C) (pureTensor k j) := by
  obtain ⟨_, _, _, 𝒜, _, i, _, _, _, -⟩ := Canon.exists_dense_generator C
  have hP := isLocallyPresentable k j (C := C) hj
  have := Canon.hasColimitsOfSize_of_isLocallyPresentable (Product k j C)
  refine BraidedDualizability.isDeligneKellyProduct_iff.2
    { isLocallyPresentable := hP
      isCocontinuousBilinear := isCocontinuousBilinear_pureTensor k j
      isEquivalence := fun L _ _ _ _ => ?_ }
  have := Canon.hasColimitsOfSize_of_isLocallyPresentable L
  have := isEquivalence_postcomp (k := k) (j := j) (i := i) L
  exact inferInstanceAs
    ((isCocontinuousBilinear_pureTensor k j).postcomp k L).asEquivalence.core.functor.IsEquivalence

end Published3.Links.PureTensor
