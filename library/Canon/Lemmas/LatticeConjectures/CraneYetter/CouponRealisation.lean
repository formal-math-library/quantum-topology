import Canon.Lemmas.LatticeConjectures.CraneYetter.CouponBasis
import Canon.Lemmas.LatticeConjectures.CraneYetter.SymbolTransfer
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Pairs

/-!
# The coupons are realised from the theory

In the category of the fusion theory a coupon is the adjoint of a splitting followed by a
splitting; its realisation is the coupon of the category between the objects of the labels.

## Main results

* `LatticeConjectures.Skein.Splittings.Vacuum.imageCoupon_splitting`.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal
open TensorCat

namespace LatticeConjectures.Skein.Splittings.Vacuum

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]
  [HasFiniteBiproducts C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} {σ : Splittings B θ S}
  (ν : Vacuum σ)

omit [RightRigidCategory C] in
/-- **A coupon of the theory is realised as the coupon of the category.** -/
theorem imageCoupon_splitting {a b c d : M} (i : Σ e, T.V a b e × T.V c d e) :
    letI := B.braidedCategory
    letI := ν.realBraided
    imageCoupon (realFunctor T S) (adjointHom (splitting i.2.1) ≫ splitting i.2.2) =
      (realSimpleIso T S a ⊗ᵢ realSimpleIso T S b).hom ≫ σ.couponVector a b c d i ≫
        (realSimpleIso T S c ⊗ᵢ realSimpleIso T S d).inv := by
  refine (cancel_epi (realSimpleIso T S a ⊗ᵢ realSimpleIso T S b).inv).1
    (Eq.trans ?_ (Iso.inv_hom_id_assoc _ _).symm)
  refine (Iso.eq_comp_inv _).2 ?_
  have h : realProj S (gen T i.1) ≫ realIncl S (gen T i.1) = 𝟙 (realObj S (simpleObj T i.1)) :=
    (realSimpleIso T S i.1).hom_inv_id
  change ((realIncl S (gen T a) ⊗ₘ realIncl S (gen T b)) ≫
      σ.realFuse (simpleObj T a) (simpleObj T b) ≫
        realMap S (adjointHom (splitting i.2.1) ≫ splitting i.2.2) ≫
          σ.realSplit (simpleObj T c) (simpleObj T d)) ≫
      (realProj S (gen T c) ⊗ₘ realProj S (gen T d)) = σ.fuse i.2.1 ≫ σ.split c d i.1 i.2.2
  rw [← σ.realFuse_realMap_adjoint i.2.1, ← σ.realIncl_realMap_splitting i.2.2,
    show realMap S (adjointHom (splitting i.2.1) ≫ splitting i.2.2) =
      realMap S (adjointHom (splitting i.2.1)) ≫ realMap S (splitting i.2.2) from
      (realFunctor T S).map_comp _ _]
  simp only [Category.assoc, reassoc_of% h]

end LatticeConjectures.Skein.Splittings.Vacuum
