/-
Charts at the orbits between saddles in which the two discs are coordinate planes.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Heegaard.Tunnel.TunnelCut

/-!
# Transverse discs of a flow

The orbits out of a saddle of index one form a disc and so do those into a saddle of index two.  The
discs are transverse when at every common point there is a chart with vertical orbits in which they
are coordinate planes.

## Main definitions

* `FurtherProofs.TautFoliation.IsCrossingBox`: such a chart.
* `FurtherProofs.TautFoliation.HasCrossingBoxes`: all discs are transverse.
-/

noncomputable section

open Set Filter Module Topology
open Canon (LinearZeroFlow ClosedOrientedManifold)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3}

/-- A positive chart at a point `p` of an orbit from the saddle `q` of index one to the saddle `q'`
of index two, in which the orbits are vertical and the two discs are coordinate planes, while no
other saddle has a disc. -/
structure IsCrossingBox (H : LinearZeroFlow M) (q q' p : M.carrier)
    (e : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))) : Prop where
  mem_maximalAtlas : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier
  mem_source : p ∈ e.source
  map_eq : e p = 0
  positive : ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p),
    (∀ k, mfderiv (𝓡 3) (𝓡 3) e p (b k) =
      EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
    b.orientation = (Manifold.Orientation.ofOther M.orientation).toFun p
  vertical : ∀ x ∈ e.source,
    mfderiv (𝓡 3) (𝓡 3) e x (H.field x) = EuclideanSpace.single 2 (1 : ℝ)
  comesFrom_iff : ∀ x ∈ e.source, ∀ k ∈ H.zeros 1,
    Tendsto (fun t => H.flow t x) atBot (𝓝 k) ↔ k = q ∧ e x 1 = 0
  goesTo_iff : ∀ x ∈ e.source, ∀ k ∈ H.zeros 2,
    Tendsto (fun t => H.flow t x) atTop (𝓝 k) ↔ k = q' ∧ e x 0 = 0

/-- The discs of the saddles are transverse: there are crossing boxes at all orbits from saddles of
index one to saddles of index two. -/
def HasCrossingBoxes (H : LinearZeroFlow M) : Prop :=
  ∀ q ∈ H.zeros 1, ∀ q' ∈ H.zeros 2, ∀ p, Tendsto (fun t => H.flow t p) atBot (𝓝 q) →
    Tendsto (fun t => H.flow t p) atTop (𝓝 q') → ∃ e, IsCrossingBox H q q' p e

end FurtherProofs.TautFoliation

end
