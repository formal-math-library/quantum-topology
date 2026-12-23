import Canon.Lemmas.LanglandsTheory.Hecke.Unit.OneLabel
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.ColouredTransports

/-!
# A colour acts as the projection, from universal values

A colour of the sources acts as the projection as soon as half-twisted objects have universal
lifts and the value of its image has the arrow of a unit along the trivial modification, with
universal values along it.

## Main results

* `LanglandsTheory.actsAsProjection_satakeFamily_of_universalValues`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  (hχ : IsDetRatio χ) {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hG hL hA

/-- **A colour acts as the projection over the sources** when half-twisted objects have universal
lifts and its image has the arrow of a unit along the trivial modification and universal values
along it. -/
theorem actsAsProjection_satakeFamily_of_universalValues {n : ℕ}
    (v : (colourFibre (representationFamily.proj X BG) (heckeObject.{u + 1} n)) _⦋0⦌)
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
    (hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} n) v₀)
    (hv : (S.app _ v.1).1 = (⟨_, v₀, hv₀⟩ : CorrespondenceSimplex
      (_ ≫ automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (op ⦋0⦌)))
    (lift : ∀ x : (globalHeckeSheaves χ hχ) _⦋0⦌,
      IsHalfTwistedOnCurve χ hχ x ∧
          IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ x) →
        ∀ f : (nerve HeckeActionOperad.{u + 1}) _⦋1⦌,
          (nerve HeckeActionOperad.{u + 1}).δ 1 f = (globalProjection χ hχ).app _ x →
            ∃ e, (globalHeckeSheaves χ hχ).δ 1 e = x ∧
              (IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 0 e) ∧
                IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _
                  ((globalHeckeSheaves χ hχ).δ 0 e))) ∧
              (globalProjection χ hχ).app _ e = f ∧ IsUniversalGlobalEdge χ hχ e)
    (initial : ∀ e, IsUniversalGlobalEdge χ hχ e → IsInitialGlobalEdge χ hχ e)
    {Θ : Δ[1] ⊗ (unitSingle.{u + 1} n).dropFibre (globalOperations χ hχ) ⟶ moduleFamily k}
    (hΘ : Θ ≫ moduleFamilyProj k = CartesianMonoidalCategory.lift
      (snd _ _ ≫ pullback.snd _ _ ≫ globalBase χ hχ) (fst _ _ ≫ InsertionData.emptyToOne))
    (hΘ₁ : CartesianMonoidalCategory.lift
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫ Θ =
      (unitSingle.{u + 1} n).unitMap (leftFibrations_globalOperations χ hχ hG) (unitPoints χ hχ n)
        (unitPoints_operations χ hχ n) (unitPoints_algebras χ hχ n) ≫ colourValue χ hχ n hv₀)
    (hΘc : ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (Θ.app (op ⦋1⦌) e))
    (hsupp : ∀ (v : partPoints (globalOperations χ hχ)
        (InsertionData.SingleInsertion.lastFace.{u + 1} ⋙ (unitInsertion.{u + 1} n).toBase) ⟶
          moduleFamily k)
      (hv : IsCorrespondenceSection (globalOperations χ hχ) (globalBase χ hχ) (moduleFamilyProj k)
        (InsertionData.SingleInsertion.lastFace.{u + 1} ⋙ (unitInsertion.{u + 1} n).toBase) v),
      IsUniversalGlobalEdge χ hχ ⟨_, v, hv⟩ →
      (globalHeckeSheaves.keepColours χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 1
          (⟨_, v, hv⟩ : CorrespondenceSimplex (globalOperations χ hχ) (globalBase χ hχ)
            (moduleFamilyProj k) (op ⦋1⦌))) =
        (⟨_, v₀, hv₀⟩ : CorrespondenceSimplex (_ ≫ automorphicPoints.toOperation k H X)
          (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
          (op ⦋0⦌)) →
      IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 1
          (⟨_, v, hv⟩ : CorrespondenceSimplex (globalOperations χ hχ) (globalBase χ hχ)
            (moduleFamilyProj k) (op ⦋1⦌))) ∧
        IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 1
          (⟨_, v, hv⟩ : CorrespondenceSimplex (globalOperations χ hχ) (globalBase χ hχ)
            (moduleFamilyProj k) (op ⦋1⦌)))) →
      let P := sectionsFunctor (moduleFamilyProj k)
        ((unitSingle.{u + 1} n).middleMap (unitPoints χ hχ n) (unitPoints_operations χ hχ n))
        ((unitSingle.{u + 1} n).middleMap_base (unitPoints χ hχ n) (unitPoints_operations χ hχ n)
          (unitPoints_algebras χ hχ n))
      ∀ (T' : PartTransport (globalOperations χ hχ) (globalBase χ hχ)
          (((unitInsertion.{u + 1} n).toBaseParts InsertionStage.triangle.{u + 1}).map
            (finalPush (π := (unitInsertion.{u + 1} n).positions)
              (σ := InsertionStage.triangle.{u + 1}) (unitSingle.{u + 1} n).output)))
        ⦃b' : PartSections (globalOperations χ hχ) (globalBase χ hχ) (moduleFamilyProj k)
          (((unitInsertion.{u + 1} n).toBaseParts InsertionStage.triangle.{u + 1}).obj
            (unitSingle.{u + 1} n).triangleEnd)⦄,
        let b : SectionsHo (moduleFamilyProj k) (operationPoints.base (globalOperations χ hχ)
          (globalBase χ hχ) ((unitInsertion.{u + 1} n).toBaseOperation.obj
            (unitSingle.{u + 1} n).upperOperation)) := (T'.pullFunctor (moduleFamilyProj k)).obj b'
        ∀ (g : P.obj (valueObj hv (startPart (unitSingle.{u + 1} n).output)) ⟶ P.obj b)
        {c c' : FinPtd.{u + 1}} (ψ : c ⟶ c'),
        (∀ j, ((ψ : Fin _ → Option _) j).isSome) → c' = FinPtd.of 1 →
        (sectionsIndex (moduleFamilyProj k) _).IsHomLift ψ g →
        ∃! r : valueObj hv (startPart (unitSingle.{u + 1} n).output) ⟶ b,
          (sectionsIndex (moduleFamilyProj k) _).IsHomLift ψ r ∧ P.map r = g) :
    ActsAsProjection (satakeFamily_colours_proj hχ hS) n v :=
  actsAsProjection_satakeFamily_of_transports hχ hS hG hL hA v fun _ i hi hk =>
    exists_transports_of_colour χ hχ n hv₀ hG hA lift initial hΘ hΘ₁ hΘc hsupp i hi
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hk).trans
        ((SSet.const_comp _ _).trans (congrArg SSet.const hv))))

end LanglandsTheory

end
