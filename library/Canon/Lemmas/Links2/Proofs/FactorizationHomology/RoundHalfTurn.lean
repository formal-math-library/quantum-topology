import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesBraid
import Canon.Published2.DiscEmbeddings.HalfTurn

/-!
# The half turn of two round discs

The proofs exchange two planes by the half turn of two discs inside a disc, all of them round
(`FactorizationHomology.Bridge.halfTurnPath`).  The official exchange
`FactorizationHomology.Disk2Op.braidIsotopy` turns the two halves of a plane.  The two are homotopic
once their ends are joined by the paths that widen the discs to half-planes.

## Main results

* `Published2.Links.FactorizationHomology.homotopic_halfTurnPath`
* `Published2.Links.FactorizationHomology.halfTurnPath_homotopic_halfTurn`: the same with the
  official path `Published2.DiscEmbeddings.halfTurn`.
-/

universe u

open CategoryTheory

namespace Published2.Links.FactorizationHomology

open _root_.FactorizationHomology Disk2Op Bridge

/-- **The half turn of two round discs is the official half turn.**  Followed by the path that
widens the exchanged discs to half-planes it is homotopic to the path that widens the discs first,
followed by the official isotopy. -/
theorem homotopic_halfTurnPath (q : Path mulMap.toHom.{u} (swapMap.toHom.{u} ≫ mulMap.toHom))
    (hq : ∀ t, q t = (braidIsotopy t).toHom) :
    (halfTurnPath.trans swapEndPath).Homotopic (pairBack.symm.trans q) :=
  (FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).1 (pathClass_halfTurn halfTurnPath swapEndPath
    pairBack.symm q (fun _ => rfl) (fun _ => rfl)
    (fun t => congrArg (fun x => (pairFamily x).toHom) (unitInterval.symm_symm t)) hq)

/-- The half turn of two round discs is the official path `Published2.DiscEmbeddings.halfTurn`, up
to widening the discs to half-planes before or after it. -/
theorem halfTurnPath_homotopic_halfTurn :
    (halfTurnPath.{u}.trans swapEndPath).Homotopic
      (pairBack.symm.trans Published2.DiscEmbeddings.halfTurn) :=
  homotopic_halfTurnPath _ fun _ => rfl

end Published2.Links.FactorizationHomology
