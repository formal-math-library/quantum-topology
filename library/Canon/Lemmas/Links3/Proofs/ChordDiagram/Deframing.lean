import Canon.Bridge.Proofs.ChordDiagram.Deframe
import Canon.Lemmas.ChordDiagram.DeframingProjector
import Canon.Other.Proofs.Lemmas.FiniteType.Deframe.Circle

/-!
# Deframing a chord diagram on a circle

Some proofs deframe a chord diagram `D` with `n` chords by the sum of `(-Θ) ^ (n - |J|) · D_J` over
the sets `J` of its chords. This is the value of the official deframing projector on `D`.
-/

noncomputable section

namespace Published3.Links.Deframing

open Canon.FiniteType (Skeleton ChordSpace)

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **Deframing.** The deframing of a chord diagram on a circle is the value of the official
deframing projector on the same diagram. The two are compared in the official space of chord
diagrams, whose part of degree `n` is the space of the proofs (`ChordDiagram.Space.degreeEquiv`). -/
theorem deframe_agreement (D : Canon.FiniteType.ChordDiagram Skeleton.circle n) :
    ((ChordDiagram.Space.degreeEquiv 1 n R).symm (D.deframe R) : ChordDiagram.Space R 1) =
      ChordDiagram.deframingProjector R
        (ChordDiagram.Space.of R (ChordDiagram.OnCircles.ofOther D)) := by
  rw [ChordDiagram.Space.coe_degreeEquiv_symm, ChordDiagram.deframingProjector_eq_deframe,
    ← ChordDiagram.unframedSection_toReduced, ChordDiagram.Space.toReduced_of,
    ← ChordDiagram.Space.ofUnframed_ofDiagram, ChordDiagram.Space.unframedSection_ofUnframed]
  exact congrArg (ChordDiagram.Space.ofFramed 1 n R) ((ChordSpace.deframe_ofDiagram D).symm.trans
    (ChordSpace.deframeOnComponents_eq_deframe (ChordSpace.ofDiagram R D)).symm)

end Published3.Links.Deframing
