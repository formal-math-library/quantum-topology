import Canon.Lemmas.FurtherNotions.RanFactorisation.DisjointFamily
import Canon.Lemmas.SatakeTheory.Existence.FamilyTuples
import Canon.Lemmas.SatakeTheory.Existence.Joins.Positions

/-!
# Sheaves over tuples of sets of clusters

A sheaf over a tuple of sets of clusters, in the family of sheaves over families of disjoint finite
subsets of a curve, is a tuple of sheaves over the single sets of clusters.

See more: Lurie, *Higher algebra*, Definition 2.1.1.10.

## Main definitions and results

* `FurtherNotions.ClusterOperad.select`: the clusters at one position alone.
* `FurtherNotions.disjointFamily.hasProductFibre`: the sheaves over a tuple.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry SatakeTheory

noncomputable section

namespace FurtherNotions

namespace ClusterOperad

variable (X : ClusterOperad.{u}) (b : Fin X.index.card)

/-- **The clusters at one position alone.** -/
def select : X ⟶ single (X.last b) where
  index := positionIndex b
  origin c := ⟨b, c.2⟩
  index_origin c := positionIndex_self b c.1
  exists_origin_eq {d _} h := by
    obtain ⟨a, c⟩ := d
    obtain rfl := eq_of_positionIndex h
    exact ⟨⟨(0 : Fin 1), c⟩, rfl⟩

theorem keepsClusters_select : KeepsClusters (select X b) where
  last_eq h := congrArg X.last (eq_of_positionIndex h).symm
  origin_eq_iff {a s} h c c' := by
    obtain rfl := eq_of_positionIndex h
    exact ⟨fun h' => congrArg Fin.val (eq_of_heq (Sigma.mk.inj h').2), fun h' =>
      congrArg (Sigma.mk a) (Fin.ext h')⟩

/-- All other positions are forgotten. -/
theorem selectsPosition_select : SelectsPosition toFinPtd (select X b) b where
  card_eq_one := rfl
  eq_some_iff := ⟨eq_of_positionIndex, fun h => h ▸ positionIndex_self b _⟩

end ClusterOperad

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

namespace disjointFamily

instance innerFibration_proj : InnerFibration (proj X W) :=
  (isCoCartesianFibration_proj X W).1

/-- **The sheaves over a tuple of sets of clusters** are tuples of sheaves over these sets. -/
theorem hasProductFibre (c : ClusterOperad.{u}) :
    HasProductFibre (proj X W) (ClusterOperad.select c) :=
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (correspondenceFamily.proj
    (valueFamily.index ClusterOperad.output (disjointSpreads X W))
    (valueFamily.base _ (disjointSpreads.algebra X W)) (moduleFamilyProj k)) :=
      innerFibration_proj X W
  hasProductFibre_family Function.bijective_id (ClusterOperad.selectsPosition_select c)
    (valueFamily.leftFibrations_lift _ _ (disjointSpreads.leftFibrations_algebra X W))
    (fun b => valueFamily.liftsBackwardsAlong _ fun _ ha =>
      ((ClusterOperad.keepsClusters_select c b).post_of_isPartArrow ha).output_map_eq) hm.1
    (LanglandsSpectral.hasPartitionExtensions_of_isCoCartesianFamily hm)
    (isCoCartesianFibration_proj X W)

end disjointFamily

end FurtherNotions

end
