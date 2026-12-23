import Canon.Lemmas.ChordDiagram.ReducedBialgebra
import Canon.Published3.ChordDiagram.UnframedCounit

/-!
# The counit of unframed chord diagrams on a circle

The bialgebra of unframed chord diagrams on a circle that some proofs use has the counit
`ChordDiagram.ReducedSpace.counit`.  It is the official counit `Published3.unframedCounit` of the
diagrams on one circle.
-/

namespace Published3.Links

/-- **The counit of unframed chord diagrams.**  On the diagrams on one circle the official counit
is the one that the proofs use, and so it is the counit of the bialgebra of these diagrams. -/
theorem reducedSpace_counit_eq_unframedCounit (R : Type*) [CommRing R] :
    ChordDiagram.ReducedSpace.counit R = unframedCounit R 1 ∧
      Coalgebra.counit (R := R) (A := ChordDiagram.ReducedSpace R 1) = unframedCounit R 1 :=
  ⟨rfl, rfl⟩

end Published3.Links
