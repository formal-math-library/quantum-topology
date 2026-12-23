/-
Units of Deligne products and monoidal opposites are nonzero.
-/
import Mathlib.RingTheory.Flat.Basic
import Canon.Lemmas.FusionFieldTheory.Dualizable.SplitProduct
import Canon.Lemmas.TensorCat.Dual.MonoidalOppositeCat

/-!
# Nonzero units of products and opposites

The unit of a Deligne product of finite tensor categories with nonzero units is nonzero, and so
is that of the monoidal opposite of such a category.

* `TensorCat.FinTensorCat.not_isZero_unit_product`
* `TensorCat.FinTensorCat.not_isZero_unit_mop`
-/

namespace TensorCat.FinTensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite
open scoped TensorProduct

universe w

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, w, w + 1} k}

/-- The unit of a product of tensor categories with nonzero units is nonzero. -/
theorem not_isZero_unit_product (T : Product C D E) (hC : ¬ IsZero (𝟙_ C.carrier))
    (hD : ¬ IsZero (𝟙_ D.carrier)) : ¬ IsZero (𝟙_ E.carrier) := fun h => by
  obtain ⟨ε, -⟩ := T.isDeligneTensorProduct.exists_linearEquiv_hom (𝟙_ C.carrier) (𝟙_ C.carrier)
    (𝟙_ D.carrier) (𝟙_ D.carrier)
  have hz : IsZero (((Functor.curry.obj T.functor).obj (𝟙_ C.carrier)).obj (𝟙_ D.carrier)) :=
    h.of_iso (Functor.Monoidal.εIso T.functor).symm
  have : Subsingleton ((𝟙_ C.carrier ⟶ 𝟙_ C.carrier) ⊗[k] (𝟙_ D.carrier ⟶ 𝟙_ D.carrier)) :=
    ε.toEquiv.subsingleton_congr.2 ⟨fun f g => hz.eq_of_src f g⟩
  have : Nontrivial (𝟙_ C.carrier ⟶ 𝟙_ C.carrier) :=
    ⟨𝟙 _, 0, fun e => hC ((IsZero.iff_id_eq_zero _).2 e)⟩
  have : Nontrivial ((𝟙_ C.carrier ⟶ 𝟙_ C.carrier) ⊗[k] (𝟙_ D.carrier ⟶ 𝟙_ D.carrier)) :=
    TensorProduct.nontrivial_of_linearMap_injective_of_flat_left k _ _
      (LinearMap.toSpanSingleton k _ (𝟙 (𝟙_ D.carrier)))
      (smul_left_injective k fun e => hD ((IsZero.iff_id_eq_zero _).2 e))
  exact not_nontrivial ((𝟙_ C.carrier ⟶ 𝟙_ C.carrier) ⊗[k] (𝟙_ D.carrier ⟶ 𝟙_ D.carrier))
    inferInstance

/-- The unit of the monoidal opposite is nonzero when that of the category is. -/
theorem not_isZero_unit_mop (hC : ¬ IsZero (𝟙_ C.carrier)) : ¬ IsZero (𝟙_ C.mop.carrier) := by
  let _ : Preadditive C.carrierᴹᵒᵖ := mopPreadditiveStructure C.carrier
  let F : C.mop.carrier ⥤ C.carrier := (unmopEquiv C.carrier).functor
  have : F.Additive := unmopFunctor_additive C.carrier
  exact fun h => hC (F.map_isZero h)

end TensorCat.FinTensorCat
