/-
Unframed chord diagrams on circles: the spaces on a skeleton and the spaces of Gauss codes.
-/
import Canon.Lemmas.Links2.Proofs.ChordDiagram.Circles
import Canon.Lemmas.Links2.Proofs.ChordDiagram.SkeletonUnframed
import Canon.Lemmas.Links2.Proofs.ChordDiagram.Unframed

/-!
# Unframed chord diagrams on circles

The unframed chord diagrams on a skeleton are combinations of pairings of points on its lines and
circles, those on numbered circles combinations of Gauss codes.  If the skeleton consists of
circles, then the two spaces are the same in every degree, with the same classes of diagrams.

## Main results

* `Published2.Links.TangleChord.unframedCirclesEquiv`: the isomorphism.
* `Published2.Links.TangleChord.coe_unframedCirclesEquiv_ofDiagram`: its value at a diagram.
-/

noncomputable section

namespace Published2.Links.TangleChord

open _root_.ChordDiagram

variable (k n : ℕ) (R : Type*) [CommRing R]

/-- **The unframed chord diagrams on a skeleton of `k` circles are those on `k` numbered circles**,
in every degree and over every commutative ring. -/
def unframedCirclesEquiv :
    SkeletonChord.UnframedSpace R (TangleSkeleton.ofLink k) n ≃ₗ[R] ReducedSpace.degree R k n :=
  (unframedEquiv (TangleSkeleton.ofLink k) n R).symm.trans (ChordDiagram.unframedEquiv k n R)

variable {k n}

/-- The class of a diagram goes to the class of the Gauss code of this diagram. -/
theorem coe_unframedCirclesEquiv_ofDiagram (D : (TangleSkeleton.ofLink k).ChordGenerator n) :
    (unframedCirclesEquiv k n R (SkeletonChord.ofDiagram R D) : ReducedSpace R k) =
      ReducedSpace.of R (OnCircles.ofOther ((circlesEquiv k n).symm (Quotient.mk _ D))) := by
  have h : (unframedEquiv (TangleSkeleton.ofLink k) n R).symm (SkeletonChord.ofDiagram R D) =
      Canon.FiniteType.ChordSpace.ofDiagram R ((circlesEquiv k n).symm (Quotient.mk _ D)) :=
    (LinearEquiv.symm_apply_eq _).2 (unframedEquiv_ofDiagram R D).symm
  exact (congrArg (fun x => (ChordDiagram.unframedEquiv k n R x : ReducedSpace R k)) h).trans
    (ChordDiagram.coe_unframedEquiv_ofDiagram k n R _)

end Published2.Links.TangleChord

end
