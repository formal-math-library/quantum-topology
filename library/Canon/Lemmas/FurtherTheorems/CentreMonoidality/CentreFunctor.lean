/-
The Drinfeld centre as a symmetric monoidal functor: products of centres and of bimodule
endofunctors.
-/
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.CentreVect
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.Coherence
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.EndDeligne
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.Indecomposable
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.PairMonoidal
import Canon.Lemmas.FurtherTheorems.SymmetricCentre.BraidedUnique
import Canon.Lemmas.TensorCat.KongZheng.Composites.Nonzero
import Canon.Lemmas.TensorCat.KongZheng.EndBimoduleClosed
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndRelativeProduct
import Canon.Lemmas.TensorCat.KongZheng.Identity.CentralMonoidal
import Canon.Lemmas.TensorCat.KongZheng.Invariance.Equivalent
import Canon.FurtherTheorems.SymmetricCentre

/-!
# The centre functor with its values on products

In characteristic zero the Drinfeld centre of a product of two indecomposable multifusion
categories is the product of their centres, and the bimodule endofunctors of a product of two
bimodule categories form the product of the two categories of bimodule endofunctors.

* `FurtherTheorems.CentreMonoidality.centreProduct`: the product of two centres.
* `FurtherTheorems.CentreMonoidality.endBimoduleProduct`: the product of two monoidal bimodules of
  endofunctors.
* `FurtherTheorems.CentreMonoidality.centreFunctor`: the centre functor as a symmetric monoidal
  functor.
-/

noncomputable section

universe w v

namespace FurtherTheorems.CentreMonoidality

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat SymmetricCentre

open Functor.LaxMonoidal Functor.OplaxMonoidal

open DrinfeldCenter (linearMonoidalCat)

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- The tensor product of a multitensor category is right exact and linear in each variable. -/
theorem isRightExactBilinear_curriedTensor (k : Type w) [Field k] (C : Type*) [Category* C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [h : IsMultitensor k C] :
    IsRightExactBilinear k (curriedTensor C) :=
  have := h.monoidalPreadditiveB
  have := h.monoidalLinear
  isRightExactBilinear_curriedTensor_of_rigid k C h.rigid

section Product

variable {C C' E : FinTensorCat.{w, v, v} k}

/-- A presentation of a finite tensor category as a product of two multifusion categories is a
completion under direct sums. -/
theorem isDeligneProduct_functor (hC : IsMultifusion k C.carrier) (hC' : IsMultifusion k C'.carrier)
    (T : FinTensorCat.Product C C' E) : IsDeligneProduct k T.functor :=
  have : IsSemisimple C.carrier := IsMultifusion.toIsSemisimple (k := k)
  have : IsSemisimple C'.carrier := IsMultifusion.toIsSemisimple (k := k)
  isDeligneProduct_of_isDeligneTensorProduct T.isDeligneTensorProduct

variable [CharZero k]

/-- The centre of a product of two indecomposable multifusion categories is the product of their
centres, through the functor of pairs of central objects. -/
def centreProduct (hC : IsIndecomposableMultifusion k C.carrier)
    (hC' : IsIndecomposableMultifusion k C'.carrier) (T : FinTensorCat.Product C C' E) :
    BraidedProduct k (linearMonoidalCat k C.carrier) (linearMonoidalCat k C'.carrier)
      (linearMonoidalCat k E.carrier) where
  functor := DrinfeldCenter.pairFunctor (isDeligneProduct_functor hC.1 hC'.1 T)
  monoidal := DrinfeldCenter.pairFunctorMonoidal (isDeligneProduct_functor hC.1 hC'.1 T)
  isProdBraided := DrinfeldCenter.isProdBraided_pairFunctor (isDeligneProduct_functor hC.1 hC'.1 T)
  isDeligneTensorProduct := by
    have := hC.1
    have := hC'.1
    have hT := isDeligneProduct_functor hC.1 hC'.1 T
    have := isFusion_center_of_isIndecomposable k (isIndecomposable hC)
    have := isFusion_center_of_isIndecomposable k (isIndecomposable hC')
    have := isFusion_center hT (isIndecomposable hC) (isIndecomposable hC')
    have : IsSemisimple (DrinfeldCenter C.carrier) := IsMultifusion.toIsSemisimple (k := k)
    have : IsSemisimple (DrinfeldCenter C'.carrier) := IsMultifusion.toIsSemisimple (k := k)
    have : IsSemisimple (DrinfeldCenter E.carrier) := IsMultifusion.toIsSemisimple (k := k)
    exact (isDeligneProduct_pairFunctor hT (isIndecomposable hC)
      (isIndecomposable hC')).isDeligneTensorProduct
  tensor_bilinear := by
    have := hC.1
    have := hC'.1
    have := isFusion_center (isDeligneProduct_functor hC.1 hC'.1 T) (isIndecomposable hC)
      (isIndecomposable hC')
    exact isRightExactBilinear_curriedTensor k (DrinfeldCenter E.carrier)

end Product

section Bimodule

variable [CharZero k] {C₁ C₂ C D₁ D₂ D : FinTensorCat.{w, v, v} k}
  (hC₁ : IsIndecomposableMultifusion k C₁.carrier) (hC₂ : IsIndecomposableMultifusion k C₂.carrier)
  (hD₁ : IsIndecomposableMultifusion k D₁.carrier) (hD₂ : IsIndecomposableMultifusion k D₂.carrier)
  {S : FinTensorCat.Product C₁ C₂ C} {T : FinTensorCat.Product D₁ D₂ D} {M : FinBimodCat k C₁ D₁}
  {M' : FinBimodCat k C₂ D₂} {P : FinBimodCat k C D} (E : FinBimodCat.ExternalProduct M M' S T P)
  [IsSemisimple C₁.carrier] [IsSemisimple C₂.carrier] [IsSemisimple D₁.carrier]
  [IsSemisimple D₂.carrier] [IsSemisimple M.carrier] [IsSemisimple M'.carrier]

attribute [local instance] prodFstMonoidal prodSndMonoidal

/-- The functor `(F, G) ↦ F ⊠ G` between the monoidal bimodules of endofunctors. -/
def endBimoduleFunctor :
    M.endBimodule.carrier × M'.endBimodule.carrier ⥤ P.endBimodule.carrier :=
  endProduct (exists_isProductFunctor_end E)

/-- The functor `(F, G) ↦ F ⊠ G` is monoidal for the componentwise tensor product. -/
instance endBimoduleFunctorMonoidal : (endBimoduleFunctor E).Monoidal :=
  endProductMonoidal (exists_isProductFunctor_end E)

/-- The bimodule endofunctors of a product of two bimodule categories form the product of the two
monoidal bimodules of endofunctors. -/
def endBimoduleProduct (hM : ∃ m : M.carrier, ¬ IsZero m) (hM' : ∃ m : M'.carrier, ¬ IsZero m) :
    BimoduleProduct (centreProduct hC₁ hC₂ S) (centreProduct hD₁ hD₂ T) M.endBimodule
      M'.endBimodule P.endBimodule where
  functor := endBimoduleFunctor E
  monoidal := endBimoduleFunctorMonoidal E
  isDeligneTensorProduct := by
    have := hC₁.1
    have := hC₂.1
    have := hD₁.1
    have := hD₂.1
    have := (isDeligneProduct_functor hC₁.1 hC₂.1 S).isMultifusion
    have := (isDeligneProduct_functor hD₁.1 hD₂.1 T).isMultifusion
    have : IsSemisimple P.carrier :=
      (isLocallyFinite_and_isSemisimple (isDeligneProduct_externalProduct E)).2
    have := M.isMultifusion_endCat
    have := M'.isMultifusion_endCat
    have := P.isMultifusion_endCat
    have : IsSemisimple M.endCat := IsMultifusion.toIsSemisimple (k := k)
    have : IsSemisimple M'.endCat := IsMultifusion.toIsSemisimple (k := k)
    have : IsSemisimple P.endCat := IsMultifusion.toIsSemisimple (k := k)
    exact (isDeligneProduct_endProduct E (isIndecomposable hC₁) (isIndecomposable hC₂)
      (isIndecomposable hD₁) (isIndecomposable hD₂) hM hM').isDeligneTensorProduct
  centralIso := NatIso.ofComponents (fun q => centralPairIso E (exists_isProductFunctor_end E)
    (isDeligneProduct_functor hC₁.1 hC₂.1 S) (isDeligneProduct_functor hD₁.1 hD₂.1 T) q.1.1 q.2.1
    q.1.2 q.2.2) fun f => centralPairIso_naturality E (exists_isProductFunctor_end E)
      (isDeligneProduct_functor hC₁.1 hC₂.1 S) (isDeligneProduct_functor hD₁.1 hD₂.1 T) f.1.1 f.2.1
      f.1.2 f.2.2
  centralIso_isMonoidal := by
    refine isMonoidal_of_pair _ ?_ fun p p' q q' => ?_
    · refine Eq.trans ?_ ((ε_comp_centralPairIso E (exists_isProductFunctor_end E)
        (isDeligneProduct_functor hC₁.1 hC₂.1 S) (isDeligneProduct_functor hD₁.1 hD₂.1 T)).trans ?_)
      · refine congrArg (fun t => ε (endBimoduleFunctor E) ≫ (endBimoduleFunctor E).map t ≫ _) ?_
        exact Prod.ext (Category.id_comp _) (Category.id_comp _)
      · refine ((DrinfeldCenter.forget P.endCat).map_comp _ _).trans ?_
        exact congrArg (fun t => t ≫ _) (Category.id_comp _).symm
    · refine Eq.trans ?_ ((μ_comp_centralPairIso E (exists_isProductFunctor_end E)
        (isDeligneProduct_functor hC₁.1 hC₂.1 S) (isDeligneProduct_functor hD₁.1 hD₂.1 T)
        p.1 p'.1 q.1 q'.1 p.2 p'.2 q.2 q'.2).trans ?_)
      · refine congrArg (fun t => μ (endBimoduleFunctor E) _ _ ≫
          (endBimoduleFunctor E).map t ≫ _) ?_
        exact Prod.ext (Category.id_comp _) (Category.id_comp _)
      · refine congrArg (fun t => _ ≫ t) (((DrinfeldCenter.forget P.endCat).map_comp _ _).trans ?_)
        exact congrArg (fun t => t ≫ _) (Category.id_comp _).symm
  centralIso_halfBraiding p p' x x' := centralPairIso_comp_halfBraiding E
    (exists_isProductFunctor_end E) (isDeligneProduct_functor hC₁.1 hC₂.1 S)
    (isDeligneProduct_functor hD₁.1 hD₂.1 T) p.1 p'.1 p.2 p'.2 x x'

end Bimodule

variable [CharZero k]

/-- The centre functor with its values on products of multifusion categories. -/
def centreFunctor : SymmetricMonoidalFunctor k
    (fun C : FinTensorCat.{w, v, v} k => linearMonoidalCat k C.carrier) fun M => M.endBimodule where
  isNondegenerate {C} hC := by
    have := hC.1
    exact ⟨isFusion_center_of_isIndecomposable k (isIndecomposable hC),
      hasTrivialMugerCenter_center_of_isIndecomposable k (isIndecomposable hC)⟩
  isClosed {_ _ M} hM := by
    have := hM.1.1
    have := hM.2.1.1
    have := hM.2.2.1
    exact ⟨M.isMultifusion_endCat, M.isClosed_endBimodule (isIndecomposable hM.1)
      (isIndecomposable hM.2.1) hM.2.2.2⟩
  map_congr _ h := h.endBimodule
  map_id {C} _ := FinBimodCat.isEquivalent_endBimodule_regular C
  map_comp {_ _ _ M N P} hM hN c := by
    have := hM.1.1
    have := hM.2.1.1
    have := hN.2.1.1
    have := hM.2.2.1
    have := hN.2.2.1
    have hP : IsSemisimple P.carrier :=
      IsRelativeDeligneProduct.isSemisimple_of_isMultifusion.{w, v, v} M.rightAction_bilinear
        N.leftAction_bilinear c.isRelativeDeligneProduct
    exact c.nonempty_relativeProduct_endBimodule (isIndecomposable hM.1) (isIndecomposable hM.2.1)
      (isIndecomposable hN.2.1) hM.2.2.2 hN.2.2.2
      (IsRelativeDeligneProduct.exists_not_isZero.{w, v, v} (isIndecomposable hM.2.1)
        M.rightAction_bilinear N.leftAction_bilinear c.isRelativeDeligneProduct hM.2.2.2 hN.2.2.2)
  μIso hC hC' T := centreProduct hC hC' T
  μIso_natural {_ _ _ _ _ _ M M' _} hM hM' _ _ h := by
    have : IsSemisimple M.carrier := hM.2.2.1
    have : IsSemisimple M'.carrier := hM'.2.2.1
    have := hM.1.1.toIsSemisimple
    have := hM'.1.1.toIsSemisimple
    have := hM.2.1.1.toIsSemisimple
    have := hM'.2.1.1.toIsSemisimple
    exact ⟨endBimoduleProduct hM.1 hM'.1 hM.2.1 hM'.2.1 h hM.2.2.2 hM'.2.2.2⟩
  associativity h₁ h₂ h₃ h₁₂ h₂₃ T₁₂ T₂₃ T T' h :=
    isAssociatedProduct_pairFunctor (isDeligneProduct_functor h₁.1 h₂.1 T₁₂)
      (isDeligneProduct_functor h₂.1 h₃.1 T₂₃) (isDeligneProduct_functor h₁.1 h₂₃.1 T)
      (isDeligneProduct_functor h₁₂.1 h₃.1 T') h
  unit hV := isBraidedEquivalent_center hV
  left_unitality hV hC hV' T h := isLeftUnitProduct_pairFunctor
    (isDeligneProduct_functor hV.1 hC.1 T) (exists_sum_through_unit hV') h
  braided hC hC' T := exists_iso_pairFunctor_swap
    (isDeligneProduct_functor hC.1 hC'.1 T) (isDeligneProduct_functor hC'.1 hC.1 T.swap)

end FurtherTheorems.CentreMonoidality
