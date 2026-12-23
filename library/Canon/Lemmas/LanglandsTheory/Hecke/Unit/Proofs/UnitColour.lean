import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Proofs.UnitColourProjection
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.ColourSupport
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitImageValues

/-!
# The unit colour acts as the projection

The value of a Satake functor at the trivial representations has no values off the unit locus
given injective triples, so its colour is acyclic away from trivial modifications.  The colour with
one label therefore acts as the projection as soon as that value has the class one on trivial
modifications and pullback along them is bijective on arrows out of sheaves acyclic away from them.

## Main results

* `LanglandsTheory.actsAsProjection_satakeFamily_unitColour`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat ClassicalLanglands CartesianMonoidalCategory
  LanglandsStatement SSet LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hH : HopfAlgebra.IsReductive k H) (hχ : IsDetRatio χ)
  (hS : UnitAssociative.HasUnitValues P S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hH hG hL hA

/-- **The unit colour with one label acts as the projection**, given injective triples, class one
on trivial modifications and bijectivity of pullback along them. -/
theorem actsAsProjection_satakeFamily_unitColour
    (htriples : UnitAssociative.HasInjectiveTriples P (UnitAssociative.unitImage S)
      (UnitAssociative.unitImage_proj hS.1))
    (hclass : ∀ {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
      (hv₀ : IsCorrespondenceSection
        (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        (colourChain.{u} 0) v₀),
      (S.app _ (sectionColour (unitRepresentations X BG) (unitRepresentations_proj X BG)
        (heckeObject 0)).1).1 = (⟨_, v₀, hv₀⟩ : CorrespondenceSimplex
        (_ ≫ automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        (op ⦋0⦌)) →
      ∀ x : (Prestack.QCoh
          (chainPrestack χ hχ hG (droppedOperation.{u} 0)).deRham : SSet.{u + 1}) _⦋0⦌,
        (homVertexEquiv _ _).symm x.1.1.1 = trivialValue hχ hG hv₀ →
          Prestack.sheafClass x = 1)
    (hbij : ∀ [Quasicategory
        (QCoh (chainPrestack χ hχ hG (actedOperation.{u} 0)).deRham : SSet.{u + 1})]
      {M N : qcohHo.obj (op (chainPrestack χ hχ hG (actedOperation.{u} 0)).deRham)},
      (∀ y, ClassicalPrestack.classicalPointAt y ∈
          Kashiwara.avoiding _ (trivialLocus χ hχ 0 hG) → ∀ (i : ℤ) a,
        ((valueTuple _ M.as.as y).obj a).toDGModule.HomologyVanishes i) →
      ((chainPrestack χ hχ hG _).hoCentre (actedSign χ hχ 0 hG)).app M = 𝟙 M →
      ((chainPrestack χ hχ hG _).hoCentre (actedSign χ hχ 0 hG)).app N = 𝟙 N →
      Function.Bijective ((sheafPullback
        (ClassicalPrestack.deRhamMap (trivialFibreMap χ hχ 0 hG))).map : (M ⟶ N) → _)) :
    ActsAsProjection (satakeFamily_colours_proj hχ hS.1) 0
      (sectionColour (unitRepresentations X BG) (unitRepresentations_proj X BG)
        (heckeObject 0)) := by
  refine actsAsProjection_satakeFamily_of_supported hH hχ hS.1 hG hL hA _ hclass
    (fun hv₀ hv T y hy j => homologyVanishes_colourImage 0 χ hχ hG hv₀ hH
      (fun y' hy' m => ?_) T y hy j) hbij
  exact UnitAssociative.forall_homologyVanishes_offUnit_colour hS hH htriples hv₀ hv y' hy' m

end LanglandsTheory

end
