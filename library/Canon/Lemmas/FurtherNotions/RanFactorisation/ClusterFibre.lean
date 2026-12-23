import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.LanglandsTheory.LevelFibre.IdentityPoints
import Canon.Lemmas.FurtherNotions.RanFactorisation.DisjointFamily
import Canon.Lemmas.FurtherNotions.RanFactorisation.ValueFibre

/-!
# The sheaves over one set of clusters

The family of sheaves over families of disjoint subsets has, over one set of clusters, the sheaves
on the prestack `W_Ran` over the families with these clusters as its fibre.

## Main definitions and results

* `FurtherNotions.disjointFamily.fromSheaves`: the sheaves in the fibre, with
  `FurtherNotions.disjointFamily.isEquivalence_fromSheaves`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet CartesianMonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement

noncomputable section

namespace FurtherNotions

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) (m : ℕ)

namespace disjointFamily

/-- The points over the identity of one set of clusters. -/
abbrev identityPoints :
    valueFamily.pointsAt ClusterOperad.output (disjointSpreads X W)
        (Operation.identity (ClusterOperad.single.{u} m) (0 : Fin 1)) ⟶
      Prestack.dgPoints (disjointSpread X W m) :=
  valueFamily.value _ _ _

variable [CharZero k]

/-- The sheaves over families with given clusters, in the fibre. -/
def fromSheaves : (Prestack.QCoh (disjointSpread X W m) : SSet.{u + 1}) ⟶
    fibre (proj X W) (nerveEquiv.symm (ClusterOperad.single.{u} m)) :=
  correspondenceFamily.sectionsToFibre (ClusterOperad.eq_zero m) _ _ _ _ (identityPoints X W m)
    (valueFamily.value_base _ (disjointSpreads.algebra X W) _)

/-- They are sections over the points over the identity. -/
theorem fromSheaves_ι : fromSheaves X W m ≫ (fibre _ _).ι =
    correspondenceFamily.ofSections (ClusterOperad.eq_zero m) _ _ _ _ (identityPoints X W m)
      (valueFamily.value_base _ (disjointSpreads.algebra X W) _) :=
  rfl

/-- **They are the fibre.** -/
theorem isEquivalence_fromSheaves : IsEquivalence (fromSheaves X W m) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := InfinityCat.quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  have := (isCoCartesianFibration_proj X W).1
  have : Quasicategory (LanglandsSpectral.tupleFibre
      (valueFamily.index ClusterOperad.output (disjointSpreads X W))
      (valueFamily.base ClusterOperad.output (disjointSpreads.algebra X W))
      (moduleFamilyProj k) (ComposableArrows.mk₀ (ClusterOperad.single.{u} m))) :=
    quasicategory_fibre (proj X W) (nerveEquiv.symm (ClusterOperad.single.{u} m))
  have hm := isCoCartesianFibration_moduleFamilyProj k
  have : IsIso (identityPoints X W m) := valueFamily.isIso_value _ _ _
  exact LanglandsTheory.LevelFibre.isEquivalence_sectionsToFibre _ _ _ _ _ _ _ hm
    (MarkedPair.descends_of_isIso hm.1 _)

end disjointFamily

end FurtherNotions

end
