import Canon.Bridge.Proofs.ChordDiagram.Unframed

/-!
# Connected sum of a chord diagram with a diagram on a circle

Some proofs splice a chord diagram on a circle into one component of a chord diagram on any
skeleton. On a skeleton of circles this is the official connected sum along that circle. The
official space of chord diagrams collects the diagrams with any number of chords, and its part of
degree `d` is the space of the diagrams with `d` chords that the proofs use.
-/

noncomputable section

namespace Published3.Links.ConnectedSum

open Canon.FiniteType (Skeleton FramedChordSpace)

variable {R : Type*} [CommRing R] {k i j d : ℕ}

/-- **Connected sum.** The sum of a chord diagram on `k` circles and a chord diagram on one circle,
spliced into the circle `c` of the first, is the official connected sum along that circle. Both are
compared in the official space of chord diagrams, whose parts of one degree are the spaces of the
proofs (`ChordDiagram.Space.degreeEquiv`). -/
theorem connectSumAt_agreement (c : Fin k) (h : i + j = d)
    (a : FramedChordSpace R (Skeleton.circles k) i) (b : FramedChordSpace R Skeleton.circle j) :
    ((ChordDiagram.Space.degreeEquiv k d R).symm (FramedChordSpace.connectSumAt (.inl c) h a b) :
        ChordDiagram.Space R k) =
      ChordDiagram.Space.connectedSum c
        ((ChordDiagram.Space.degreeEquiv 1 j R).symm b : ChordDiagram.Space R 1)
        ((ChordDiagram.Space.degreeEquiv k i R).symm a : ChordDiagram.Space R k) := by
  simp only [ChordDiagram.Space.coe_degreeEquiv_symm]
  exact ChordDiagram.Space.ofFramed_connectSumAt R c h a b

end Published3.Links.ConnectedSum
