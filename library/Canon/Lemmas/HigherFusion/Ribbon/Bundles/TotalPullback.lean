import Canon.Lemmas.HigherFusion.Ribbon.Bundles.CubeMaps
import Canon.Lemmas.HigherFusion.Ribbon.Strata.SimplexMaps

/-!
# Total spaces of pull-backs

A constructible bundle over the simplex pulls back along smooth maps of the parameters and along the
operators of the simplex.  The total space of the pull-back is the pull-back of the total space: its
points are those of the product of the total space with the new parameters and the new simplex that
have the same image in the old ones.

## Main definitions

* `HigherFusion.WalledBundle.totalBelow`: the map of the total spaces.

## Main results

* `HigherFusion.WalledBundle.isClosedEmbedding_totalBelow`,
  `HigherFusion.WalledBundle.range_totalBelow`: the total space of a pull-back.
-/

open Set Topology

noncomputable section

namespace HigherFusion.WalledBundle

open ParameterSpace (IsSmooth)
open Region (unzipMap unzipMap_mem_Ioc unzipMap_mem_face lower_unzipMap)
open ConstructibleBundle (isSmooth_pullParam isSmooth_unzipParam)

variable {P Q : ParameterSpace} {m n : ℕ} (X : WalledBundle P n) {g : Q.Point → P.Point}
  (hg : IsSmooth g) (θ : Fin (m + 1) →o Fin (n + 1)) {j : Fin (m + 1)}

include hg in
/-- The maps of the cubes of an operator of the simplex and of a map of the parameters. -/
theorem isCubeMap_unzipMap : IsCubeMap θ fun j => Prod.map g (unzipMap θ j) where
  isSmooth j := (isSmooth_pullParam hg (θ j)).comp (isSmooth_unzipParam θ j)
  mapsTo_stratum j _ hb := unzipMap_mem_Ioc θ j hb
  mem_face h _ hb := unzipMap_mem_face θ h hb
  map_lower h b _ := Prod.ext rfl (lower_unzipMap θ h b.2).symm

/-- The point of an unzip under a point of the unzip of a pull-back. -/
def pointBelow (x : (((X.pull g hg).reindex θ).unzip j).space) : (X.unzip (θ j)).space :=
  X.pointAlong (isCubeMap_unzipMap hg θ) x

/-- The map of the total space of a pull-back. -/
def totalBelow (z : ((X.pull g hg).reindex θ).TotalSpace) : X.TotalSpace :=
  X.totalAlong (isCubeMap_unzipMap hg θ) z

/-- The map of the total space on the unzips. -/
theorem totalBelow_toTotal (x : (((X.pull g hg).reindex θ).unzip j).space) :
    X.totalBelow hg θ (toTotal x) = toTotal (X.pointBelow hg θ x) :=
  X.totalAlong_toTotal (isCubeMap_unzipMap hg θ) x

/-- The map of the total space lies over the map of the simplices. -/
theorem base_totalBelow (z : ((X.pull g hg).reindex θ).TotalSpace) :
    base (X.totalBelow hg θ z) = Prod.map g (stdSimplex.map θ) (base z) :=
  Prod.ext rfl (Region.simplexPoint_unzipMap θ z.1 ⟨z.2.1.2.2, _⟩)

/-- The total space of a pull-back is closed in the product of the total space with the parameters
and the simplex. -/
theorem isClosedEmbedding_totalBelow :
    IsClosedEmbedding fun z => (X.totalBelow hg θ z, base z) :=
  X.isClosedEmbedding_totalAlong (isCubeMap_unzipMap hg θ)

/-- The total space of a pull-back consists of the points over the image of the simplex. -/
theorem range_totalBelow : range (fun z => (X.totalBelow hg θ z, base z)) =
    {p | base p.1 = Prod.map g (stdSimplex.map θ) p.2} :=
  X.range_totalAlong (isCubeMap_unzipMap hg θ) fun j _ u =>
    Prod.ext rfl (Region.simplexPoint_unzipMap θ j ⟨u, _⟩).symm

end HigherFusion.WalledBundle

end
