import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.LanglandsSpectral.HK.Family.OutputFibration
import Canon.Lemmas.FurtherNotions.RanFactorisation.JoinedSubsets
import Canon.Lemmas.FurtherNotions.RanFactorisation.KeptClusters
import Canon.Lemmas.FurtherNotions.RanFactorisation.OutputValues

/-!
# Sheaves over families of disjoint subsets, with their factorisation

The quasi-coherent sheaves on the prestacks `W_Ran` over families of pairwise disjoint finite
subsets of a curve form a family over the operators on their clusters.  Its coCartesian edges are
exterior products, restricted to the disjoint locus, and restrictions along unions.

## Main definitions and results

* `FurtherNotions.disjointFamily`: the family, with `FurtherNotions.disjointFamily.proj`.
* `FurtherNotions.disjointFamily.isCoCartesianFibration_proj`: it is a coCartesian fibration.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet CartesianMonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement LanglandsSpectral

noncomputable section

namespace FurtherNotions

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The dg algebras of the points. -/
def disjointSpreads.algebra :
    disjointSpreads X W ⟶ (Functor.const ClusterNumber.{u}).obj (DGAlgebra k) where
  app m := Prestack.dgPoints.algebra (disjointSpread X W m.last)
  naturality _ _ _ := (Prestack.dgPointsMap_algebra _).trans (Category.comp_id _).symm

/-- The points are left fibrations over them. -/
theorem disjointSpreads.leftFibrations_algebra (m : ClusterNumber.{u}) :
    leftFibrations ((algebra X W).app m) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (Prestack.isPullback_dgPoints _)
    (disjointSpread X W m.last).2

/-- **Sheaves over families of disjoint subsets**, with their exterior products and restrictions
along unions. -/
def disjointFamily : SSet.{u + 1} :=
  correspondenceFamily (valueFamily.index ClusterOperad.output (disjointSpreads X W))
    (valueFamily.base ClusterOperad.output (disjointSpreads.algebra X W)) (moduleFamilyProj k)

namespace disjointFamily

/-- The numbers of clusters. -/
def proj : disjointFamily X W ⟶ nerve ClusterOperad.{u} :=
  correspondenceFamily.proj _ _ _

/-- They are a coCartesian fibration. -/
theorem isCoCartesianFibration_proj [CharZero k] : IsCoCartesianFibration (proj X W) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  exact isCoCartesianFibration_proj_of_liftsAlongOutputs
    (valueFamily.leftFibrations_lift _ _ (disjointSpreads.leftFibrations_algebra X W))
    (valueFamily.liftsAlongOutputs _ ClusterOperad.output_map_eq) hm.1
    (hasPartitionExtensions_of_isCoCartesianFamily hm)

end disjointFamily

end FurtherNotions

end
