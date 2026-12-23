import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.DirectClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.ClosedQuotient

/-!
# Direct images near a closed substack

The derived direct image of a sheaf vanishes near a closed substack as soon as its extension classes
over the charts do, locally in the étale topology. If this holds for the part of a sheaf that
is supported on the inverse image of the open complement, then the derived direct image commutes
with the restriction to the closed substack.

## Main results

* `FurtherNotions.WebsterWilliamson.isZero_closedPart_of_ext`: the criterion for the vanishing.
* `FurtherNotions.WebsterWilliamson.isIso_closedPart_map_toClosed`: the change of base.
-/

open CategoryTheory Limits Abelian DerivedCategory Opposite WebsterWilliamson QuotientStack
open StatementNotions.EtaleCohomology
open _root_.StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {V : OpenPart S}

/-- Let the derived direct image of the part of a sheaf on an open substack vanish near a closed
substack. Then the direct image of the restriction to the complement of the open substack agrees
with the direct image of the sheaf near the closed substack. -/
theorem isIso_closedPart_map_toClosed {T : QuotientStack k}
    (G : WeilSheaf T F R ⥤ WeilSheaf S F R) [G.Additive] (U : OpenPart T) {O : WeilSheaf T F R}
    (h : IsZero ((closedPart F R V false).obj (G.rightDerivedFunctorPlus.obj
      ((Plus.singleFunctor _ 0).obj ((restriction F R U ⋙ extensionByZero F R U).obj O)))))
    (m : ℤ) :
    IsIso ((closedPart F R V false).map (G.rightDerivedFunctorPlus.map
      ((toClosed F R U).app (((Plus.singleFunctor _ 0).obj O)⟦m⟧)))) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R V false
  obtain ⟨_, _⟩ := exists_isTriangulated_extension F R U false
  let := G.rightDerivedPlusCommShift
  have := G.isTriangulated_rightDerivedFunctorPlus
  let adj := extensionByZeroAdjunction F R U
  have := preservesFiniteLimits_extension adj (Charts.restrictionAdjunction F R U)
  have := adj.leftAdjoint_preservesColimits
  have := adj.rightAdjoint_preservesLimits
  have := (Charts.restrictionAdjunction F R U).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits (restriction F R U ⋙ extensionByZero F R U) :=
    comp_preservesFiniteColimits _ _
  have : PreservesFiniteLimits (restriction F R U ⋙ extensionByZero F R U) :=
    comp_preservesFiniteLimits _ _
  obtain ⟨δ, hδ⟩ := (isLocalisation_extension adj (Charts.restrictionAdjunction F R U)).1
    (((Plus.singleFunctor _ 0).obj O)⟦m⟧)
  refine (Pretriangulated.Triangle.isZero₁_iff_isIso₂ _ ((closedPart F R V
    false).map_distinguished _ (G.rightDerivedFunctorPlus.map_distinguished _ hδ))).1 ?_
  refine ((shiftFunctor _ m).map_isZero h).of_iso ?_
  exact (closedPart F R V false).mapIso (G.rightDerivedFunctorPlus.mapIso
    (((extension F R U false).commShiftIso m).app _ ≪≫
      (shiftFunctor _ m).mapIso ((rightDerivedSingleIso _).app O)) ≪≫
        (G.rightDerivedFunctorPlus.commShiftIso m).app _) ≪≫
          ((closedPart F R V false).commShiftIso m).app _

variable {B : Type*} [Category* B] [Abelian B] [HasExt.{w} B] [HasDerivedCategory B]
  [EnoughInjectives B] {U : WeilSheaf S F R ⥤ B} [U.Additive] [PreservesFiniteLimits U]
  [PreservesFiniteColimits U] {G : B ⥤ WeilSheaf S F R} [G.Additive] (adj : U ⊣ G) {L : B}

include adj

/-- The higher direct images of an object vanish near a closed part, if the extensions of the free
sheaves do. -/
theorem isZero_closedPart_of_ext (h : ∀ (q : Chart S F) (P : PrimeSpectrum q.ring) (d : ℕ)
      (x : Ext (U.obj (Sheaf.freeYoneda (etaleTopology S F) q (ModuleCat.of R R))) L d),
      ∃ (q' : Chart S F) (g : q' ⟶ q), Chart.IsEtale g ∧
        P ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧
          (q'.point ∈ V.1 q'.ring ∨
            (Ext.mk₀ (U.map (freeYonedaMap g))).comp x (zero_add d) = 0)) :
    IsZero ((closedPart F R V false).obj
      (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor B 0).obj L))) := by
  let K := (Plus.singleFunctor B 0).obj L
  obtain ⟨_, _⟩ := exact_cokernel_counit (extensionByZeroAdjunction F R V)
    (Charts.restrictionAdjunction F R V)
  refine (isZero_rightDerived_iff (cokernel (extensionByZeroAdjunction F R V).counit) _).2
    fun n ↦ ?_
  obtain hn | hn := lt_or_ge n 0
  · have : (G.rightDerivedFunctorPlus.obj K).IsGE 0 :=
      isGE_rightDerivedFunctorPlus G inferInstance
    exact Functor.map_isZero _ (Plus.isZero_homology_of_isGE _ 0 n hn)
  · lift n to ℕ using hn with d
    refine .of_iso ?_ ((cokernel (extensionByZeroAdjunction F R V).counit).mapIso
      ((Plus.homologyFunctor _ d).mapIso (G.rightDerivedFunctorPlus.mapIso
        ((shiftFunctorZero _ ℤ).app K).symm)))
    let H := (Plus.homologyFunctor _ d).obj (G.rightDerivedFunctorPlus.obj (K⟦(0 : ℤ)⟧))
    have hπ := isOpenQuotient_cokernel_π V H
    have := hπ.epi
    refine IsZero.of_epi_eq_zero ((cokernel.π (extensionByZeroAdjunction F R V).counit).app H)
      (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦ ModuleCat.hom_ext (LinearMap.ext
        fun t ↦ (hπ.app_eq_zero_iff (q := q.unop) t).2 fun P ↦ ?_))))
    obtain ⟨q₁, g₁, hg₁, ⟨P, rfl⟩, x, hx⟩ := exists_directClass_eq adj (d := d) (neg_add_cancel _)
      (neg_add_cancel _) t P
    obtain ⟨q₂, g₂, hg₂, hP, h | h⟩ := h q₁ P d x
    · obtain ⟨P, rfl⟩ := hP
      exact ⟨q₂, g₂ ≫ g₁, .inl h, hg₂.comp hg₁, ⟨P, rfl⟩⟩
    · obtain ⟨q₃, g₃, hg₃, ⟨P, rfl⟩, h⟩ := (vanishesAt_directClass_iff adj (neg_add_cancel _)
        (neg_add_cancel _) x P).2 ⟨q₂, g₂, hg₂, hP, h⟩
      refine ⟨q₃, g₃ ≫ g₁, .inr ?_, hg₃.comp hg₁, ⟨P, rfl⟩⟩
      rw [hx] at h
      exact (ConcreteCategory.congr_hom (H.obj.map_comp g₁.op g₃.op) t).trans h

end FurtherNotions.WebsterWilliamson
