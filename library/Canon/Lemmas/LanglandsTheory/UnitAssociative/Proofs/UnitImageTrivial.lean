import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitImageValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitLineValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitTrivial

/-!
# A Satake functor carries the trivial representations to the structure crystal

The value of a Satake functor at the trivial representations over one point is perverse,
half-twisted and the delta crystal at the unit over every rational point.  Given injective triples
it has no values off the unit locus, and given unit triples at most lines on it, so its pullback
along the unit section is the structure crystal as soon as it is its own square.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.

## Main results

* `LanglandsTheory.UnitAssociative.sheafClass_unitCrystal_unitImage`: the pullback is trivial.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  ClassicalLanglands LanglandsStatement AlgebraicGeometry

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : HasUnitValues P S)

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] in
/-- The value at the trivial representations is half-twisted. -/
theorem isHalfTwisted_unitImage
    (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})) :
    IsHalfTwisted ((unitImage S).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))) :=
  (vertex_mem_fullSubcomplex_iff _).1 ((unitRepresentations X BG ≫ S).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))).2

include hS in
/-- **A Satake functor carries the trivial representations to the structure crystal along the unit
section**, given injective triples, unit triples and idempotence of the pullback. -/
theorem sheafClass_unitCrystal_unitImage (hH : HopfAlgebra.IsReductive k H)
    (htriples : HasInjectiveTriples P (unitImage S) (unitImage_proj hS.1))
    (hunit : HasUnitTriples (unitImage S) (unitImage_proj hS.1))
    (hsq : sheafClass (unitCrystal hH _ (unitImage_app_fst hS)) *
        sheafClass (unitCrystal hH _ (unitImage_app_fst hS)) =
      sheafClass (unitCrystal hH _ (unitImage_app_fst hS))) :
    sheafClass (unitCrystal hH _ (unitImage_app_fst hS)) = 1 :=
  sheafClass_unitCrystal_eq_one hH _ (unitImage_app_fst hS)
    (isEquivalence_toAnimated k) (hS.isPerverse _) (isHalfTwisted_unitImage S)
    (fun y hy d => forall_homologyVanishes_offUnit_of_hasUnitValues hS hH htriples y hy d)
    (hS.isDelta _)
    (fun w hw => fieldValues_unitSection_of_hasUnitTriples (unitImage S) (unitImage_proj hS.1) hH
      rfl (isQuasiIsoAt_inertMove hH hS.1) hunit w hw)
    hsq

end LanglandsTheory.UnitAssociative

end
