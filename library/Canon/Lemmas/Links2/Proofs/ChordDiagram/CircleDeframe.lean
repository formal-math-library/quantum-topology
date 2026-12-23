/-
The diagram with one chord and the deframing of chord diagrams on a circle: the versions of the
proofs and the official ones.
-/
import Canon.Bridge.Proofs.ChordDiagram.Deframe
import Canon.Lemmas.Links2.Proofs.ChordDiagram.CircleAlgebra
import Canon.Other.Proofs.Lemmas.FiniteType.Deframe.Circle
import Canon.Published2.ChordDiagram.Theta

/-!
# Deframing chord diagrams on a circle

The diagram `Θ` with one chord that the proofs use is the official one.  The deframing embeds the
unframed chord diagrams on a circle into the framed ones.  That of the proofs is the official one,
over every commutative ring.

## Main statements

* `Published2.Links.CircleDeframe.ofOther_theta`: the diagram with one chord.
* `Published2.Links.CircleDeframe.sumEquiv_deframe`: the deframing.
-/

open Canon.FiniteType (Skeleton FramedChordSpace ChordSpace)
open Published2.Links.CircleAlgebra (sumEquiv unframedSumEquiv)

namespace Published2.Links.CircleDeframe

/-- The diagram `Θ` of the proofs is the official one. -/
theorem ofOther_theta :
    ChordDiagram.OnCircles.ofOther (k := 1) Canon.FiniteType.ChordDiagram.theta =
      Published2.SingleChord.theta := by
  refine Subtype.ext (congrArg ChordDiagram.codes (funext fun c => ?_))
  obtain rfl := Subsingleton.elim c 0
  rfl

/-- **The deframing of a sum of unframed diagrams with `n` chords on a circle** is the official
one. -/
theorem sumEquiv_deframe {R : Type*} [CommRing R] {n : ℕ} (x : ChordSpace R Skeleton.circle n) :
    sumEquiv R (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n (ChordSpace.deframe x)) =
      ChordDiagram.unframedSection R 1
        (unframedSumEquiv R (DirectSum.lof R ℕ (ChordSpace R Skeleton.circle) n x)) := by
  have h : unframedSumEquiv R (DirectSum.lof R ℕ (ChordSpace R Skeleton.circle) n x) =
      ChordDiagram.Space.ofUnframed 1 n R x := DirectSum.toModule_lof R n x
  rw [h, ChordDiagram.Space.unframedSection_ofUnframed]
  refine (DirectSum.toModule_lof R n _).trans ?_
  exact congrArg (ChordDiagram.Space.ofFramed 1 n R)
    (ChordSpace.deframeOnComponents_eq_deframe x).symm

end Published2.Links.CircleDeframe
