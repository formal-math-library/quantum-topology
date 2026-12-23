import Canon.InfinityCat.TensorPresentable
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.RationalVectorSpaces.Generators
import Canon.Lemmas.FoundationalLemmas.TensorPresentableTensor
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.SSet.CompactIso
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Rational vector spaces are ⊗-presentable

The symmetric monoidal infinity-category of vector spaces over `ℚ` with their tensor product is
⊗-presentable relative to `ℵ₁`: all small colimits exist, the mapping spaces are small, the
spaces with countable bases are compact and generate, and the tensor product with each space
preserves colimits.

## Main results

* `RatVect.isPresentableRelativeTo_underlying`: presentability of the underlying category.
* `RatVect.isTensorPresentable_vectTensor`: the ⊗-presentability.
-/

open CategoryTheory Simplicial SSet InfinityCat Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped Cardinal

noncomputable section

namespace FoundationalLemmas.TensorPresentable.RatVect

/-- The underlying infinity-category is presentable relative to `ℵ₁`. -/
theorem isPresentableRelativeTo_underlying :
    IsPresentableRelativeTo.{0} ℵ₁ (underlying vectTensor.proj : SSet.{1}) :=
  ⟨exists_isColimitCocone_of_iso underlyingIso exists_isColimitCocone,
    exists_small_isWeakEquivalence_homSpace_of_iso underlyingIso
      exists_small_isWeakEquivalence_homSpace,
    exists_generators_of_iso underlyingIso exists_generators⟩

/-- The tensor product over `ℚ` with a space preserves small colimits of the nerve. -/
theorem preservesSmallColimits_tensorWith (W : Vect) :
    SSet.PreservesSmallColimits.{0}
      (underlyingIso.inv ≫ nerveMap (tensorWith W) ≫ underlyingIso.hom) :=
  fun K hK _ _ hc => (mapsToColimit_of_isIso underlyingIso.inv hc).comp fun c' hc' =>
    ((InfinityCat.preservesSmallColimits_iff (nerveMap (tensorWith W))).2
      (fun K _ => preservesColimitsOfShape_tensorWith K W) K hK _ c' hc').comp fun _ hc'' =>
        mapsToColimit_of_isIso underlyingIso.hom hc''

/-- **Vector spaces over `ℚ` with their tensor product are ⊗-presentable** relative to `ℵ₁`. -/
theorem isTensorPresentable_vectTensor : vectTensor.IsTensorPresentable.{0} ℵ₁ := by
  obtain ⟨T, hT, hT'⟩ := exists_isTensorProduct
  refine (isTensorPresentable_iff_of_isTensorProduct hT ℵ₁).2 ⟨Cardinal.isRegular_aleph_one,
    Cardinal.aleph0_lt_aleph_one, isPresentableRelativeTo_underlying, fun V => ?_⟩
  obtain ⟨W, hW⟩ : ∃ W : Vect, underlyingIso.hom.app (op ⦋0⦌) (nerveEquiv.symm W) = V :=
    ⟨nerveEquiv (underlyingIso.inv.app _ V),
      (congrArg (fun t => underlyingIso.hom.app (op ⦋0⦌) t) (nerveEquiv.symm_apply_apply _)).trans
        (Iso.inv_hom_id_app_apply underlyingIso (op ⦋0⦌) V)⟩
  rw [← hW, hT' W]
  exact preservesSmallColimits_tensorWith W

end FoundationalLemmas.TensorPresentable.RatVect
