import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Proofs.UnitColour
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.UnitClass
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitImageTrivial

/-!
# The unit colour has the class one on trivial modifications

The value of a Satake functor at the trivial representations pulls back to the structure crystal
along the unit section, given injective triples and unit triples.  So its colour has the class one
on trivial modifications as soon as both values are their own squares.

## Main results

* `LanglandsTheory.sheafClass_trivialValue_unitColour_eq_one`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat ClassicalLanglands CartesianMonoidalCategory
  LanglandsStatement SSet LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

open UnitAssociative (HasInjectiveTriples HasUnitTriples HasUnitValues unitImage_app_fst
  unitImage_proj) in
/-- **The unit colour has the class one on trivial modifications**, given injective triples, unit
triples and idempotence of its values along the unit section and on trivial modifications. -/
theorem sheafClass_trivialValue_unitColour_eq_one (hH : HopfAlgebra.IsReductive k H)
    (hχ : IsDetRatio χ) (hS : HasUnitValues P S)
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (htriples : HasInjectiveTriples P (UnitAssociative.unitImage S) (unitImage_proj hS.1))
    (hunit : HasUnitTriples (UnitAssociative.unitImage S) (unitImage_proj hS.1))
    (hsq : sheafClass (unitCrystal hH _ (unitImage_app_fst hS)) *
        sheafClass (unitCrystal hH _ (unitImage_app_fst hS)) =
      sheafClass (unitCrystal hH _ (unitImage_app_fst hS)))
    (hidem : ∀ x : (QCoh (chainPrestack χ hχ hG (droppedOperation.{u} 0)).deRham :
        SSet.{u + 1}) _⦋0⦌,
      (homVertexEquiv _ _).symm x.1.1.1 = trivialValue hχ hG
        (isCorrespondenceSection_sectionAt (UnitAssociative.unitImage S)
          (unitImage_proj hS.1) (colourChain.{u} 0)) →
      sheafClass x * sheafClass x = sheafClass x)
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
    (hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} 0) v₀)
    (hv : (S.app _ (sectionColour (unitRepresentations X BG) (unitRepresentations_proj X BG)
        (heckeObject 0)).1).1 = (⟨_, v₀, hv₀⟩ : CorrespondenceSimplex
        (_ ≫ automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        (op ⦋0⦌)))
    (x : (QCoh (chainPrestack χ hχ hG (droppedOperation.{u} 0)).deRham : SSet.{u + 1}) _⦋0⦌)
    (hx : (homVertexEquiv _ _).symm x.1.1.1 = trivialValue hχ hG hv₀) :
    sheafClass x = 1 := by
  obtain rfl : v₀ = sectionAt (UnitAssociative.unitImage S) (unitImage_proj hS.1)
      (colourChain.{u} 0) :=
    congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 (hv.symm.trans
      (exists_sectionAt (UnitAssociative.unitImage S) (unitImage_proj hS.1)
        (colourChain.{u} 0)).choose_spec)).2)
  refine sheafClass_trivialValue_eq_one hχ hG hH hv₀ ?_ x hx (hidem x hx)
  have key : ∀ {M N : (localHeckeSheaves k H X) _⦋0⦌} (_ : M = N) (hM hN),
      grassmannianRestriction (n := 0) M hM = grassmannianRestriction (n := 0) N hN := by
    rintro M _ rfl hM hN
    rfl
  rw [← key (show (UnitAssociative.unitImage S).app (op ⦋0⦌) _ = _ from hv)
    (unitImage_app_fst hS) rfl]
  exact UnitAssociative.sheafClass_unitCrystal_unitImage hS hH htriples hunit hsq

end LanglandsTheory

end
