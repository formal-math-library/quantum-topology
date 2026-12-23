/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.LanglandsSatake.Convolution.LiftLinear
import Canon.Lemmas.LanglandsSatake.Exact.DualityInvariance
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Pullback
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.Exactness
import Canon.Lemmas.LanglandsSatake.Fibre.CutClass

/-!
# The direct image of a fibre as a cut

For a product `Z` of `X` with the parameters and a function `s` from the parameters, `N ↦ p^* N`
followed by the target of the cut at `s` is the direct image of the fibre. As the target is the
tensor product with `O[1/s]/O`, the inverse image of a module of the parameters, it is exact and
linear, being an external product by that module.  An exchange of the cuts with external products
exchanges these direct images with them and carries maps out of the cut to maps out of the cut of
products.

## Main definitions

* `LanglandsSatake.sliceImage`: `N ↦ p^* N ⊗ O[1/s]/O`.
* `LanglandsSatake.sliceExchange`: products commute with the direct image of the fibre.
* `LanglandsSatake.cutComparison`: a map out of the cut, on products.

## Main results

* `LanglandsSatake.exact_pullback_comp_tensorFunctor`: tensor products with inverse images.
* `LanglandsSatake.nonempty_cutCokernel_pullback_iso`: `O[1/s]/O` comes from the parameters.
* `LanglandsSatake.exact_sliceImage`: exactness and linearity.
* `LanglandsSatake.app_comp_cutComparison`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

variable {k : Type u} [Field k] [CharZero k] {X S Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth S.hom] [Smooth Z.hom] (p : Z ⟶ X) (q : Z ⟶ S)
  (H : IsPullback p.left q.left X.hom S.hom)

include H in
/-- **Inverse image along one projection, tensored with an inverse image along the other,** is
exact and linear. -/
theorem exact_pullback_comp_tensorFunctor {Q : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (N : SheafOfModules.{u} (differentialOperatorSheaf S)) (e : (modulePullback q).obj N ≅ Q) :
    PreservesFiniteLimits (modulePullback p ⋙ (tensorFunctor Z).flip.obj Q) ∧
      PreservesFiniteColimits (modulePullback p ⋙ (tensorFunctor Z).flip.obj Q) ∧
      (modulePullback p ⋙ (tensorFunctor Z).flip.obj Q).Additive ∧
      (modulePullback p ⋙ (tensorFunctor Z).flip.obj Q).Linear k := by
  let F := modulePullback p ⋙ (tensorFunctor Z).flip.obj ((modulePullback q).obj N)
  obtain ⟨_, _⟩ := exact_pullbackTensor_left H N
  have : (modulePullback p).Linear k := linear_transferPullback p
  have := (linear_tensorFunctor ((modulePullback q).obj N)).2
  let i : F ≅ modulePullback p ⋙ (tensorFunctor Z).flip.obj Q :=
    Functor.isoWhiskerLeft _ ((tensorFunctor Z).flip.mapIso e)
  -- exactness is known for this spelling, additivity and linearity for the other
  let i' : (transferBimodule p).sheafTensorOnSheaves ⋙
      (tensorFunctor Z).flip.obj ((transferBimodule q).sheafTensorOnSheaves.obj N) ≅
      modulePullback p ⋙ (tensorFunctor Z).flip.obj Q :=
    Functor.isoWhiskerLeft _ ((tensorFunctor Z).flip.mapIso e)
  exact ⟨preservesFiniteLimits_of_natIso i', preservesFiniteColimits_of_natIso i',
    Functor.additive_of_iso i, Functor.linear_of_iso k i⟩

/-- **The direct image of the fibre as a cut**: `N ↦ p^* N ⊗ O[1/s]/O`. -/
def sliceImage (s : Γ(Z.left, ⊤)) : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z) :=
  modulePullback p ⋙ cutTarget s

omit [Smooth X.hom] [Smooth Z.hom] in
/-- **`O[1/s]/O` is the inverse image of that of the parameters**, as soon as `O[1/s]` is. -/
theorem nonempty_cutCokernel_pullback_iso [Flat q.left] {r : Γ(S.left, ⊤)} {s : Γ(Z.left, ⊤)}
    (a : (modulePullback q).obj (localFunctions r) ≅ localFunctions s)
    (ha : (modulePullback q).map (localFunctionsUnit r) ≫ a.hom =
      transferPullbackEval q ≫ localFunctionsUnit s) :
    Nonempty ((modulePullback q).obj (localQuotient r) ≅
      localQuotient s) := by
  have := (isStalkFlat_transferBimodule q).preservesFiniteColimits_sheafTensorOnSheaves
  exact ⟨PreservesCokernel.iso (modulePullback q) (localFunctionsUnit r) ≪≫
    cokernel.mapIso _ _ (transferPullbackEvalIso q) a ha⟩

include H in
/-- **The direct image of the fibre is exact and linear.** -/
theorem exact_sliceImage [Flat q.left] {r : Γ(S.left, ⊤)} {s : Γ(Z.left, ⊤)}
    (a : (modulePullback q).obj (localFunctions r) ≅ localFunctions s)
    (ha : (modulePullback q).map (localFunctionsUnit r) ≫ a.hom =
      transferPullbackEval q ≫ localFunctionsUnit s) :
    PreservesFiniteLimits (sliceImage p s) ∧ PreservesFiniteColimits (sliceImage p s) ∧
      (sliceImage p s).Additive ∧ (sliceImage p s).Linear k := by
  obtain ⟨e⟩ := nonempty_cutCokernel_pullback_iso q a ha
  exact exact_pullback_comp_tensorFunctor p q H _ e

section Exchange

variable {A₁ A₀ A₂ D D₀ : Type*} [Category* A₁] [Category* A₀] [Category* A₂] [Category* D]
  [Category* D₀] {B : A₁ ⥤ A₂ ⥤ D} {B₀ : A₀ ⥤ A₂ ⥤ D₀} {P : A₀ ⥤ A₁} {P' : D₀ ⥤ D}
  {C : A₁ ⥤ A₁} {C' : D ⥤ D}
  (π : P ⋙ B ≅ B₀ ⋙ (Functor.whiskeringRight A₂ D₀ D).obj P')
  (lam : C ⋙ B ≅ B ⋙ (Functor.whiskeringRight A₂ D D).obj C')

/-- An exchange of inverse images and one of cuts with products, composed. -/
def cutExchange : (P ⋙ C) ⋙ B ≅ B₀ ⋙ (Functor.whiskeringRight A₂ D₀ D).obj (P' ⋙ C') :=
  NatIso.ofComponents (fun M => lam.app (P.obj M) ≪≫
      ((Functor.whiskeringRight A₂ D D).obj C').mapIso (π.app M)) fun {M M'} f => by
    show B.map (C.map (P.map f)) ≫ lam.hom.app _ ≫
        ((Functor.whiskeringRight A₂ D D).obj C').map (π.hom.app M') =
      (lam.hom.app _ ≫ ((Functor.whiskeringRight A₂ D D).obj C').map (π.hom.app M)) ≫ _
    rw [← Functor.comp_map C B, lam.hom.naturality_assoc]
    simp only [Category.assoc, Functor.comp_map, ← Functor.map_comp]
    refine congrArg (fun g => lam.hom.app _ ≫ g) ?_
    exact (congrArg _ (π.hom.naturality f)).trans (Functor.map_comp _ _ _)

variable {X : A₁} {X₀ : A₀}

/-- A map out of a cut into the direct image of the fibre, on products, natural in the second
factor. -/
def cutComparison (θ : C.obj X ⟶ (P ⋙ C).obj X₀) :
    B.obj X ⋙ C' ⟶ B₀.obj X₀ ⋙ P' ⋙ C' :=
  lam.inv.app X ≫ B.map θ ≫ (cutExchange π lam).hom.app X₀

/-- The comparison after the exchange of the cut is the map followed by the exchange. -/
theorem app_comp_cutComparison (θ : C.obj X ⟶ (P ⋙ C).obj X₀) (Y : A₂) :
    (lam.hom.app X).app Y ≫ (cutComparison π lam θ).app Y =
      (B.flip.obj Y).map θ ≫ ((cutExchange π lam).hom.app X₀).app Y := by
  simp [cutComparison]

end Exchange

variable {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [Smooth (X ⨯ Y).hom]
  [Smooth (Z ⨯ Y).hom] {s : Γ(Z.left, ⊤)} {s' : Γ((Z ⨯ Y).left, ⊤)}

/-- **External products commute with the direct image of the fibre**, given that they commute
with cuts. -/
def sliceExchange
    (lam : cutTarget s ⋙ externalProduct Z Y ≅
      externalProduct Z Y ⋙ (Functor.whiskeringRight _ _ _).obj (cutTarget s')) :
    sliceImage p s ⋙ externalProduct Z Y ≅ externalProduct X Y ⋙
      (Functor.whiskeringRight _ _ _).obj (sliceImage (prod.map p (𝟙 Y)) s') :=
  cutExchange (externalProductBaseExchange p) lam

end LanglandsSatake

end
