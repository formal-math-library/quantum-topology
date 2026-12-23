import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.ClassifyingArtin
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AnimatedExcision
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.FibresOfEvaluation
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SliceRestrictions
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SpreadPathsAffine

/-!
# Fibres of restriction of local systems to tuples are affine

For a classifying stack over a curve, a fibre of restriction of local systems to a tuple of points
over an affine is affine over the product of the local systems with it.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.isAffineMorphism_fibreToProd_classifyingStack`: the fibres.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite DerivedGeometry
open InfinityCat LanglandsStatement

noncomputable section

attribute [local instance] DivisionRing.toRatAlgebra

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- **The fibres of restriction to tuples are affine over the products** for a classifying
stack. -/
theorem isAffineMorphism_fibreToProd_classifyingStack
    (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj) (hη : IsClassifyingStack k H η)
    (ι : Type u) [Finite ι] [Nonempty ι] (U : Prestack k) (u₀ : U ⟶ spreadPrestack X BG ι) :
    IsAffineMorphism (Prestack.dgPointsMap (Prestack.pathReplacement.proj
      (fibreToProd (forgetTuple X BG ι) u₀ (restrictToTuple X BG ι)))) :=
  isAffineMorphism_fibreToProd_restrictToTuple X BG ι
    (isAffineMorphism_ends_spread X BG ι hη.2.1 (hasAffineDiagonal_of_isClassifyingStack hη)
      isAffineMorphism_partInclusion_nilArrows_animated
      (restricts_ι_of_isNilpotent_mul_animated fun _ _ hv _ hx a _ hP hPa _ hW hw =>
        isAffineMorphism_partInclusion_of_isStronglyInitial hv hx a hP hPa hW hw))
    U u₀

end LanglandsSpectral

end
