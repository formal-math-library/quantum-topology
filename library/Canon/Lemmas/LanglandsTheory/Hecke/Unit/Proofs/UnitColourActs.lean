import Canon.Lemmas.LanglandsTheory.Hecke.Unit.OneLabelTransports
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.MiddlePoints
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.UnitArrow

/-!
# A colour acts as the projection when its value on trivial modifications is a unit

The points with trivial modification over the projection are the dg points of the prestack of
chains there.  So when the sheaf that the colour gives on them has the class one, its family has
the arrow of a unit, and the colour acts as the projection as soon as half-twisted objects have
universal lifts and the values of these are universal along the trivial modification.

## Main results

* `LanglandsTheory.exists_colourSection`: the image of a colour as a section.
* `LanglandsTheory.actsAsProjection_satakeFamily_of_sheafClass`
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

/-- The value of the colour on the dg points of the chains over the projection. -/
abbrev trivialValue {n : ℕ}
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
    (hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} n) v₀) :
    (Prestack.dgPoints (chainPrestack χ hχ hG (droppedOperation.{u} n)).deRham : SSet.{u + 1}) ⟶
      moduleFamily k :=
  (operationSpaceIso χ hχ hG (droppedOperation.{u} n)).hom ≫
    (unitSingle.{u + 1} n).unitMap (leftFibrations_globalOperations χ hχ hG) (unitPoints χ hχ n)
      (unitPoints_operations χ hχ n) (unitPoints_algebras χ hχ n) ≫ colourValue χ hχ n hv₀

include hS in
/-- The image of a colour over the Hecke tuple is a section on the chain of its colour. -/
theorem exists_colourSection {n : ℕ}
    (v : (colourFibre (representationFamily.proj X BG) (heckeObject.{u + 1} n)) _⦋0⦌) :
    ∃ (v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k)
      (hv₀ : IsCorrespondenceSection
        (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        (colourChain.{u} n) v₀),
      (S.app _ v.1).1 = (⟨_, v₀, hv₀⟩ : CorrespondenceSimplex
        (_ ≫ automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        (op ⦋0⦌)) := by
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hS.choose (op ⦋0⦌)) v.1
  have h₂ := (vertex_mem_fibre_iff _ _ _).1 v.2
  exact exists_eq_mk (S.app _ v.1).1
    ((h₁.trans h₂).trans (ComposableArrows.ext₀ rfl))

include hG hL hA

/-- **A colour acts as the projection over the sources** when half-twisted objects have universal
lifts, the sheaf of its value on the chains with trivial modification has the class one, and
universal values are universal along the trivial modification. -/
theorem actsAsProjection_satakeFamily_of_sheafClass {n : ℕ}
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
    (hclass : ∀ x : (Prestack.QCoh
        (chainPrestack χ hχ hG (droppedOperation.{u} n)).deRham : SSet.{u + 1}) _⦋0⦌,
      (homVertexEquiv _ _).symm x.1.1.1 = trivialValue hχ hG hv₀ →
        Prestack.sheafClass x = 1)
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
    ActsAsProjection (satakeFamily_colours_proj hχ hS) n v := by
  have := isIso_keptPointsAt_keptColourDgPoints χ hχ (colourIdentity n)
  have hψ := operationSpaceIso_hom_base χ hχ hG (droppedOperation.{u} n)
  let U := (unitSingle.{u + 1} n).unitMap (leftFibrations_globalOperations χ hχ hG)
    (unitPoints χ hχ n) (unitPoints_operations χ hχ n) (unitPoints_algebras χ hχ n)
  have hV : (U ≫ colourValue χ hχ n hv₀) ≫ moduleFamilyProj k =
      CartesianMonoidalCategory.lift (pullback.snd _ _ ≫ globalBase χ hχ)
        (SSet.const InsertionData.onePoint) := by
    refine (Category.assoc _ _ _).trans ((congrArg (U ≫ ·) (keptValue_proj algebraEmbedding
      (moduleFamilyProj k) (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ)
      (pullback.lift_snd _ _ _) (colourIdentity n) ⟨_, v₀, hv₀⟩ (colourPart n)
      (colourPart_toOperation n) (colourPart_toFinPtd n))).trans ?_)
    refine (comp_lift _ _ _).trans (congrArg₂ CartesianMonoidalCategory.lift ?_
      (SSet.comp_const _ _))
    refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (ι₁ ≫ ·) (InsertionData.SingleInsertion.carry_β _ _ _ _ _)).trans ?_
    rw [SSet.ι₁_fst_assoc]
  have hVc : ∀ e, IsCoCartesianEdge (moduleFamilyProj k)
      ((U ≫ colourValue χ hχ n hv₀).app (op ⦋1⦌) e) := fun e =>
    isCoCartesianEdge_keptValue algebraEmbedding (moduleFamilyProj k) (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) (colourIdentity n) ⟨_, v₀, hv₀⟩ (colourPart n)
      (colourPart_toOperation n) _
  obtain ⟨x, hx⟩ := exists_sheaf_eq_map (operationSpaceIso χ hχ hG _).hom hψ hV hVc
  obtain ⟨Θ, hΘ, hΘ₁, hΘc⟩ := exists_unitArrow (operationSpaceIso χ hχ hG _) hψ x hx (hclass x hx)
  exact actsAsProjection_satakeFamily_of_universalValues hχ hS hG hL hA v hv₀ hv lift initial
    hΘ hΘ₁ hΘc hsupp

end LanglandsTheory

end
