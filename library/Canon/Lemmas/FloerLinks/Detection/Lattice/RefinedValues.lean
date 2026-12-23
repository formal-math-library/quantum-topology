/-
Lemmas only: the refined curve on and off subedges.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineReach
import Canon.Lemmas.FloerLinks.Detection.Refinement.Curve

/-!
# The refined curve on subedges

The refined curve has the values of the coarse one on subedges and none on the other edges, as
`FloerLinks.Lattice.Layout.exists_subedge_passes` asks.

## Main results

* `FloerLinks.Lattice.curveChain_refined_subedge`
* `FloerLinks.Lattice.curveChain_refined_off`
-/

open Grid.Cubical
open FloerLinks.Detection (sidePlane refinedCurve refinedNext isPiece_of_onCoarse
  curveChain_refined_of_piece curveChain_refined_of_not_piece)

namespace FloerLinks.Lattice

variable {M : ℕ} {S : Finset Vertex} {next : Equiv.Perm Vertex}

/-- **On a subedge** the refined curve has the value of the coarse one. -/
theorem curveChain_refined_subedge (h : IsCurve S next) (P : Plane) (u : Vertex) (k : ℕ)
    (hk : k < M) :
    curveChain (refinedCurve M S next) (refinedNext M h) (subedgePoint M P u k)
        (P.normal.translate (subedgePoint M P u k)) =
      curveChain S next u (P.normal.translate u) := by
  rw [curveChain_refined_of_piece h
      (isPiece_of_onCoarse (by omega) (onCoarse_subedgePoint P u k)),
    coarseCube_subedgePoint P u hk]

/-- **Off the subedges** the refined curve vanishes. -/
theorem curveChain_refined_off (h : IsCurve S next) (P : Plane) (a : Vertex)
    (hne : ¬(OnCoarse M a (sidePlane P true) ∧ OnCoarse M a (sidePlane P false))) :
    curveChain (refinedCurve M S next) (refinedNext M h) a (P.normal.translate a) = 0 :=
  curveChain_refined_of_not_piece h fun _ _ hp => hne ⟨hp.ascending.1 true, hp.ascending.1 false⟩

end FloerLinks.Lattice
