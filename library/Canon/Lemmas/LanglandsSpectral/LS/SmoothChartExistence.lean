import Canon.DerivedGeometry.SingularityFunctional
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothPointInvariance
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibre

/-!
# Charts at a dg point

A dg point under a smooth point of a stack has a chart: a dg model of the smooth point maps to it.

## Main results

* `LanglandsSpectral.nonempty_smoothChartAt`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- **A dg point to which a smooth point maps has a chart.** -/
theorem nonempty_smoothChartAt (hT : InfinityCat.IsEquivalence (toAnimated k))
    {y : Y.points _⦋0⦌} (hy : IsSmoothPoint Y y) {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (h : hoObj y ⟶ hoObj w.1.1) : Nonempty (SmoothChartAt Y w) := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨v, j, hj⟩ := exists_dgPoint_model hT y
  have hv : IsSmoothPoint Y ((dgPoints.point Y).app _ v) := hy.of_isInvertibleEdge j hj
  have : IsIso (edgeClass j) := (isInvertibleEdge_iff_isIso_class j).1 hj
  obtain ⟨g, -⟩ := TwoCells.exists_homMk_eq
    (E := Y.points) (x := (dgPoints.point Y).app _ v) (y := (dgPoints.point Y).app _ w)
    (inv (edgeClass j) ≫ h)
  obtain ⟨E, -⟩ := (isEquivalence_dgPoints_fst hT Y).exists_edge_lift g
    (Edge.id ((dgPoints.point Y).app _ w))
  obtain ⟨φ, hφ⟩ := exists_algebraMap_of_edge E
  exact ⟨⟨⟨v, mem_smoothPoints_of_isSmoothPoint hv⟩, E, φ, hφ⟩⟩

end LanglandsSpectral

end
