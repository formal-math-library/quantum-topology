/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.GradedComp
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalFamily
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalFamilyDegrees
import Canon.Lemmas.LanglandsSatake.Fibre.WeightLineInstance

/-!
# Classes of one degree on the open part of a family

The open part of the family of a pair is the image of a closed immersion `σ` of the product of the
pairs with the punctured line. So when the pairs have no classes of degree `e - 1`, a fundamental
family of `σ` and inverse image reach every class of degree `e - 1` there from one of degree `e`
on the pairs.

## Main results

* `LanglandsSatake.exists_gradedComp_gradedMap_openPart_eq`
-/

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement Polynomial

noncomputable section

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.Smooth k k[X]]
  (V : SmoothVariety k) [Smooth V.obj.hom] {R : Type u} [CommRing R] [Algebra k R] [Algebra k[X] R]
  [IsScalarTower k k[X] R] [IsLocalization.Away (X : k[X]) R]
  [Smooth (V.obj ⨯ baseOver k R).hom] [CompactSpace (V.obj ⨯ baseOver k R).left]
  [PreservesFiniteLimits (modulePullback (prod.fst : V.obj ⨯ baseOver k R ⟶ _))]
  [PreservesFiniteColimits (modulePullback (prod.fst : V.obj ⨯ baseOver k R ⟶ _))]
  {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] (σ : V.obj ⨯ baseOver k R ⟶ Y)
  [PreservesFiniteLimits (pushforwardDModule σ)] [PreservesFiniteColimits (pushforwardDModule σ)]
  (γ : ∀ c, Ext (structureModule Y)
    ((pushforwardDModule σ).obj (structureModule (V.obj ⨯ baseOver k R))) c)
  (hγ : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf (V.obj ⨯ baseOver k R)),
    Function.Surjective fun w : ∀ l, Ext (structureModule (V.obj ⨯ baseOver k R)) M l =>
      gradedComp γ (gradedMap (pushforwardDModule σ) w))
  (hγd : ∀ m : ℕ, gradedPost γ ((pushforwardDModule σ).map
      (dimensionProjection (V.obj ⨯ baseOver k R) m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule Y)
      ((pushforwardDModule σ).obj (structureModule (V.obj ⨯ baseOver k R))))

set_option maxHeartbeats 400000 in
-- families of classes on the product are compared through its instances
include hγ hγd in
/-- **The classes of one degree on the open part come from the pairs**, when these have no classes
of the degree below. -/
theorem exists_gradedComp_gradedMap_openPart_eq
    {N : SheafOfModules.{u} (differentialOperatorSheaf V.obj)} (hN : IsHolonomicDModule N) {e : ℤ}
    (hdeg : degreeClasses (e - 1) (structureModule V.obj) N = ⊥)
    {x : ∀ n, Ext (structureModule Y) ((modulePullback (prod.fst : V.obj ⨯ baseOver k R ⟶ _) ⋙
      pushforwardDModule σ).obj N) n}
    (hx : x ∈ degreeClasses (e - 1) _ _) :
    ∃ y ∈ degreeClasses e (structureModule V.obj) N,
      gradedComp (gradedPost γ ((pushforwardDModule σ).map
        (transferPullbackEvalIso (prod.fst : V.obj ⨯ baseOver k R ⟶ _)).inv))
        (gradedMap (modulePullback prod.fst ⋙ pushforwardDModule σ) y) = x := by
  let q : V.obj ⨯ baseOver k R ⟶ V.obj := prod.fst
  let a := transferPullbackEvalIso q
  have hγd' : ∀ m : ℕ, gradedPost γ ((pushforwardDModule σ).map ((clopenProjection
      (differentialOperatorSheaf (V.obj ⨯ baseOver k R))
      (isClosed_dimensionLocus' (V.obj ⨯ baseOver k R) m)).app
        (structureModule (V.obj ⨯ baseOver k R)))) ∈ degreeClasses (-(m : ℤ)) (structureModule Y)
      ((pushforwardDModule σ).obj (structureModule (V.obj ⨯ baseOver k R))) := fun m => by
    rw [clopenProjection_app_structureModule]
    exact hγd m
  obtain ⟨⟨y, hy⟩, hyx⟩ := exists_gradedComp_gradedMap_comp_eq (pushforwardDModule σ) γ hγd'
    (hγ ((modulePullback q).obj N))
    (fun y : degreeClasses e (structureModule V.obj) N =>
      gradedPre a.inv (gradedMap (modulePullback q) y.1))
    (fun w hw => by
      have hw' : gradedPre a.hom w ∈ degreeClasses (e - 1) _ _ := by
        rw [mem_degreeClasses_iff, degreeProjection_gradedPre, mem_degreeClasses_iff.1 hw]
      obtain ⟨y, hy, hyw⟩ := exists_gradedMap_eq_of_puncturedLine V hN hdeg hw'
      exact ⟨⟨y, hy⟩, (congrArg (gradedPre a.inv) hyw).trans
        (by rw [gradedPre_gradedPre, a.inv_hom_id, gradedPre_id])⟩) hx
  have : QuasiCompact V.obj.hom := V.property.2.2
  have : IsSeparated V.obj.hom := V.property.2.1
  have := ClassicalLanglands.enoughInjectives_differentialOperatorSheaf V.obj
  refine ⟨y, hy, ?_⟩
  rw [gradedMap_comp, gradedPost_gradedComp, ← gradedMap_gradedPre]
  exact hyx

end LanglandsSatake

end
