/-
Lemmas only: the complement of a link of `ℝ³` is a connected manifold.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.Knot.CrowellMurasugi.MeridianGeneration

/-!
# The complement of a link of `ℝ³`

It is open, path-connected, locally path-connected and semilocally simply connected.
-/

open scoped Manifold

namespace Knot.Link

variable {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

theorem isOpen_compl_carrier : IsOpen L.carrierᶜ :=
  L.complement.isOpen

instance pathConnectedSpace_compl_carrier : PathConnectedSpace ↥L.carrierᶜ :=
  isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_carrier_compl

instance locallyPathConnectedSpace_compl_carrier : LocallyPathConnectedSpace ↥L.carrierᶜ :=
  L.isOpen_compl_carrier.locallyPathConnectedSpace

theorem semilocallySimplyConnected_compl_carrier : SemilocallySimplyConnected ↥L.carrierᶜ :=
  ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 3)) L.complement

end Knot.Link
