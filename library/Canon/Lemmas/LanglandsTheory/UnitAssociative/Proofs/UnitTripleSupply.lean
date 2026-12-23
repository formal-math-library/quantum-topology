import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitTripleGeometry
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitTripleMoves

/-!
# The supply of three steps with tensor moves over the unit

Three translations by zero give over each point of the unit locus a point of three steps, each
that point.  So the image of the trivial representations of a reductive group has the supply of
three steps with tensor moves as soon as the move of two steps is a tensor product on homology
wherever both steps are one point of the unit locus.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.UnitAssociative.hasUnitTriples_unitImage`: the supply.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Koszul
  ClassicalLanglands LanglandsStatement LanglandsSpectral

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {BG : Prestack k} (hH : HopfAlgebra.IsReductive k H)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)

include hH in
/-- **The image of the trivial representations has the supply of three steps with tensor moves**,
if the move of two steps is a tensor product on homology wherever both steps are one point of the
unit locus. -/
theorem hasUnitTriples_unitImage (P : HopfAlgebra.BorelTorus k H Λ)
    (hpair : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra R →
      ∀ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
        SSet.{u + 1}) _⦋0⦌), (Prestack.dgPoints.algebra _).app _ y = algebraVertex R →
      ClassicalPrestack.classicalPointAt y ∈ UnitLocus.unitLocus k H X 0 →
      PairMovesTensor (unitImage S) (unitImage_proj hS) (algebraVertex R)
        (deRhamPointObject _ y).obj.point) :
    HasUnitTriples (unitImage S) (unitImage_proj hS) :=
  hasUnitTriples_of_pairMoves hH hS (fun R _ y hy L _ _ _ e hu => by
    obtain ⟨a, z, b, b', ρz, ρ, ρ', j, t, t', s, ha₀, ha₀', hb, Y, Z, hY, haR, hstep, hρz, ht, ht',
      hq, hZ, -, -, -, hstep'⟩ := exists_unitTriple P hH R y hy L e hu
    exact ⟨a, z, b, b', ρz, ρ, ρ', j, t, t', s, ha₀, ha₀', hb, Y, hY, haR, hstep, hρz, ht, ht', hq,
      Z, hZ, hstep'⟩) hpair

end LanglandsTheory.UnitAssociative

end
