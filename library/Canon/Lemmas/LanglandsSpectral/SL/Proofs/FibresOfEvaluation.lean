import Canon.LanglandsStatement.RanEvaluation
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.EvaluationFibresAffine
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.FibresOverProducts

/-!
# Fibres of restriction to tuples are affine over the products

A fibre of restriction of local systems to tuples of points over an affine `U` maps to the product
of the local systems with `U`, as a base change of the paths of the spread prestack over the
tuples.  So it is affine over the product when those paths are affine.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.isAffineMorphism_fibreToProd_restrictToTuple`: the reduction.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
open LanglandsStatement
open SSet (leftFibrations VerticalPath)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **Affine fibres of evaluation.**  If the paths of the spread prestack over the tuples are
affine, the fibres of restriction to tuples are affine over the products of the local systems with
the affines of the base. -/
theorem isAffineMorphism_fibreToProd_restrictToTuple (ι : Type u)
    (h : IsAffineMorphism (VerticalPath.ends
      (mappingFibration (incidenceDeRham X ι) (targetOverTuples X W ι)).hom))
    (U : Prestack k) (u₀ : U ⟶ spreadPrestack X W ι) :
    IsAffineMorphism (Prestack.dgPointsMap (Prestack.pathReplacement.proj
      (fibreToProd (forgetTuple X W ι) u₀ (restrictToTuple X W ι)))) := by
  have := animatedAlgebras.quasicategory k
  refine (isAffineMorphism_pathReplacement_iff _).2 ?_
  exact isAffineMorphism_pathFibreProduct_overDiscrete
    (M := mappingFibration (incidenceDeRham X ι) (targetOverTuples X W ι))
    (L := (localSystems X W).obj) (U := U.obj) (u := u₀.hom)
    (r := mappingFibration.comap (tuplesDeRham X ι).proj (incidencePoint X ι) W.obj)
    (isDiscreteLeftFibration_nerveElements _ _) (tuplesDeRham X ι).property
    (mappingFibration.leftFibrations_hom
      (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ W.property))
    (localSystems X W).property U.property h

end LanglandsSpectral

end
