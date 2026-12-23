import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.InjectiveTriplesUnit
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.PairTensor
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitPairMoves
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitTripleSupply

/-!
# Three steps over the unit for a Satake functor

A Satake functor has no values off the unit locus at the trivial representations, so its universal
map at two steps is invertible where the first step is trivial, and the moves of two steps are
tensor products on homology over the points of the unit locus.  So it has the supply of three steps
with tensor moves.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.UnitAssociative.hasUnitTriples_of_hasUnitValues`: the supply.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsSpectral

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {BG : Prestack k}

/-- **A Satake functor has three steps with tensor moves over the unit.** -/
theorem hasUnitTriples_of_hasUnitValues
    {P : HopfAlgebra.BorelTorus k H Λ}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : HasUnitValues P S) (hH : HopfAlgebra.IsReductive k H) :
    HasUnitTriples (unitImage S) (unitImage_proj hS.1) := by
  have : Flat (hopfGroup k H).hom := (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.flat_algebraMap_iff.2 (inferInstanceAs (Module.Flat k H)))
  have : LocallyOfFinitePresentation (hopfGroup k H).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
      (RingHom.finitePresentation_algebraMap.2
        (Algebra.FinitePresentation.of_finiteType.1 inferInstance))
  have hL := (leftFibrations_chains (X := X) hH).1
  exact hasUnitTriples_unitImage hH hS.1 P fun R hB y _ hG =>
    pairMovesTensor_of_values (exists_isHomLift_of_leftFibrations hL)
      (existsUnique_factor_of_leftFibrations hL) (leftFibrations_localPoints hL) _ _
      (isUniversalValue_unitImage hH hS.1 (stepsChain.{u} (p := 1)) (0 : Fin 1))
      (isInvertibleEdge_valueEdgeAt_unitImage _ _ _ hH hS
        (hasInjectiveTriples_of_hasUnitValues hS hH)) hB hG

end LanglandsTheory.UnitAssociative

end
