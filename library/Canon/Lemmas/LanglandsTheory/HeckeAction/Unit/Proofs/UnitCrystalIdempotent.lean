import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.RestrictionClass
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.UnitIdempotent
import Canon.Lemmas.LanglandsTheory.UnitSection.Locus
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitFieldValues

/-!
# The value along the unit section is idempotent

Chains of two steps over the tuples of one point, whose steps and output are naturally the unit
point, make the pullback along the unit section of the restriction of a section its own square,
when the moves along the inert maps are coCartesian and those along the convolution are so at the
points whose steps are in the unit locus.

## Main results

* `LanglandsTheory.sheafClass_mul_self_unitSection`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad
open LanglandsTheory.Hecke (NatOver card_leaves_eq_one)
open LanglandsTheory.Translations (stepsOperation)
open LanglandsTheory.UnitAssociative (spaceOperations spaceAlgebras stepsChain stepsWhole inertChain
  inertPart inertMove IsStep stepPart toStepPart stepSpan spanToPart spanToIdentity)
open LanglandsTheory.UnitChains (rootedChains)

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)
  {hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ}
  {hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! m : b ⟶ c, (RootedChainPoint.toBase k H X).map m = w ∧ φ ≫ m = g}
  (hW : leftFibrations
    (lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
  (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)

include hW in
/-- **The pullback along the unit section is idempotent.** -/
theorem sheafClass_mul_self_unitSection
    (hinert : ∀ (i : Fin 2) (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
      (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
        ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))),
      IsCoCartesianEdge (moduleFamilyProj k)
        ((sectionAt F hF (inertChain.{u} i)).app _ (inertMove i a ha).edge))
    (hpair : ∀ (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
      (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
        ((SubOperation.toOperation (stepsChain.{u} (p := 1))).obj (stepsWhole (p := 1))))
      (Y : RootedChainPoint.{u, u + 1} k H X), chainsOf a = ComposableArrows.mk₀ Y →
      ∀ G : (grassmannianGerbe k H X 0).obj, G ∈ UnitLocus.unitLocus k H X 0 →
        (∀ i, IsStep (p := 1) i Y G.obj.point) →
          IsCoCartesianEdge (moduleFamilyProj k)
            ((sectionAt F hF (stepsChain.{u} (p := 1))).app _
              (moveEdge (π := FactorisationOperad.toFinPtd) (ω := spaceOperations k H X)
                (σ := stepsChain.{u} (p := 1)) (i := 0) (l := 0) (l' := 1) (j := 1) le_rfl
                (Fin.zero_le 1) le_rfl (0 : Fin 1) a ha).edge))
    {ψ : (pointsStack X (ULift.{u} (Fin 1))).toBasedCategory ⥤ᵇ
      rootedChains hR hR' (stepsOperation.{u} 1)}
    {part : ∀ i : Fin 2, (pointsStack X (ULift.{u} (Fin 1))).toBasedCategory ⥤ᵇ
      rootedChains hR hR' (stepPart.{u} i)}
    {span : ∀ i : Fin 2, (pointsStack X (ULift.{u} (Fin 1))).toBasedCategory ⥤ᵇ
      rootedChains hR hR' (stepSpan.{u} i)}
    {ζ : (pointsStack X (ULift.{u} (Fin 1))).toBasedCategory ⥤ᵇ
      rootedChains hR hR' (ColourOperation.toFactorisation.obj (colourIdentity.{u} 0))}
    (hψζ : NatOver pairToIdentity ψ ζ) (hψ : ∀ i, NatOver (toStepPart i) ψ (part i))
    (hspan : ∀ i, NatOver (spanToPart i) (span i) (part i))
    (hspanζ : ∀ i, NatOver (spanToIdentity i) (span i) ζ)
    (hζ : NatOver (𝟙 _) ζ
      ((UnitSection.unitSection hH (n := 0)).comp (rootsOverColour hR hR' 0))) :
    Prestack.sheafClass (unitCrystal hH (⟨_, sectionAt F hF (colourChain.{u} 0),
          isCorrespondenceSection_sectionAt F hF _⟩) rfl) *
        Prestack.sheafClass (unitCrystal hH (⟨_, sectionAt F hF (colourChain.{u} 0),
          isCorrespondenceSection_sectionAt F hF _⟩) rfl) =
      Prestack.sheafClass (unitCrystal hH (⟨_, sectionAt F hF (colourChain.{u} 0),
        isCorrespondenceSection_sectionAt F hF _⟩) rfl) := by
  have hc : Prestack.sheafClass (unitCrystal hH (⟨_, sectionAt F hF (colourChain.{u} 0),
      isCorrespondenceSection_sectionAt F hF _⟩) rfl) =
      HeckeAction.partClass (hlift := hR) (hfac := hR') (isPullback_localChains k H X) hW
        (isCorrespondenceSection_sectionAt F hF (colourChain.{u} 0)) (colourPart.{u} 0)
        (card_leaves_eq_one _ rfl) ζ := by
    refine (Prestack.pullbackClass_sheafClass _ _).symm.trans ?_
    refine (congrArg (Prestack.pullbackClass _) (sheafClass_grassmannianRestriction hR hR' 0 hW
      (isCorrespondenceSection_sectionAt F hF (colourChain.{u} 0))
      (card_leaves_eq_one _ rfl))).trans ?_
    refine (Prestack.pullbackClass_pullbackClass _ _ _).trans ?_
    exact (congrArg (fun f => Prestack.pullbackClass f _) (Hecke.deRhamMap_comp _ _).symm).trans
      (HeckeAction.partClass_congr (isPullback_localChains k H X) hW
        (isCorrespondenceSection_sectionAt F hF (colourChain.{u} 0)) (colourPart.{u} 0)
        (card_leaves_eq_one _ rfl) (Ψ := ζ)
        (Ψ' := (UnitSection.unitSection hH (n := 0)).comp (rootsOverColour hR hR' 0)) hζ).symm
  rw [hc]
  refine HeckeAction.partClass_mul_self hW F hF hinert hψζ hψ hspan hspanζ fun v => ?_
  let z := ClassicalPrestack.classicalPointAt v
  refine hpair _ _ (ψ.obj z).1 ?_ _ (UnitSection.unitSection_mem_unitLocus hH z) fun i => ?_
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Hecke.fibreSpaceIso_hom_chains hR hR'
      (isPullback_localChains k H X) hW
      (Hecke.partOperation (startPart (π := FactorisationOperad.toFinPtd)
        (σ := stepsChain.{u} (p := 1)) (0 : Fin 1)))) (op ⦋0⦌))
      ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap ψ)).app _ v)).trans ?_
    exact ComposableArrows.ext₀ rfl
  · obtain ⟨l, hl, -⟩ := hψ i
    obtain ⟨m, hm, -⟩ := hspan i
    obtain ⟨g, hg, -⟩ := hspanζ i
    obtain ⟨e, he, -⟩ := hζ
    exact ⟨(part i).obj z |>.1, (span i).obj z |>.1, l z, m z, g z ≫ e z, hl z, hm z,
      Hecke.IsMapOver.congr (Category.comp_id _) ((hg z).comp (he z))⟩

end LanglandsTheory

end
