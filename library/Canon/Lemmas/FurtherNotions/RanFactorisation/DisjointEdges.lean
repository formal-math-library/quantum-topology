import Canon.Lemmas.LanglandsTheory.Sections.CoCartesianValues
import Canon.Lemmas.FurtherNotions.RanFactorisation.DisjointFamily

/-!
# Exterior products of sheaves over disjoint subsets

The coCartesian edges of the family of sheaves over families of disjoint subsets are computed at
each point: the value at a point over an output is the tensor product of the values of the inputs at
its restrictions to their parts.

## Main results

* `FurtherNotions.disjointFamily.isCoCartesianEdge_iff`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial DerivedGeometry InfinityCat
  LanglandsStatement LanglandsSpectral

namespace FurtherNotions.disjointFamily

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **An edge is coCartesian exactly when its values at all points are**, in the family of tuples of
dg modules, where such edges are tensor products. -/
theorem isCoCartesianEdge_iff (e : (disjointFamily X W) _⦋1⦌) :
    IsCoCartesianEdge (proj X W) e ↔
      ∀ a, IsCoCartesianEdge (moduleFamilyProj k) (e.2.1.app _ a) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hW := valueFamily.leftFibrations_lift ClusterOperad.output _
    (disjointSpreads.leftFibrations_algebra X W)
  have hO := valueFamily.liftsAlongOutputs (F := disjointSpreads X W) (disjointSpreads.algebra X W)
    ClusterOperad.output_map_eq
  have hp := hasPartitionExtensions_of_isCoCartesianFamily hm
  exact ⟨LanglandsTheory.Sections.isCoCartesianEdge_values_of_isCoCartesianEdge hm hW hO hp,
    fun he => isCoCartesianEdge_of_extends hm.1 (extendsFromSpines_of_leftFibration hW hm.1 hp)
      (extendsFromEdge_of_coCartesian hW hO hm.1 hp he)⟩

end FurtherNotions.disjointFamily
