import Canon.Bridge.Proofs.DouglasReutter.Pachner.Step

/-!
# Oriented complexes

The proofs about bistellar moves speak of oriented complexes on an initial segment of the natural
numbers. Such a complex consists of official data: a simplicial complex and an orientation of the
triangulation that it gives.
-/

namespace Published2.Links.DouglasReutter

/-- **Oriented complexes.** An oriented complex of the proofs is a number `n`, a simplicial complex
on `n` vertices, and an official orientation, in dimension four, of its standard triangulation. -/
theorem orientedComplex_eq :
    _root_.DouglasReutter.SingularPachner.OrientedComplex =
      Σ' (n : ℕ) (K : AbstractSimplicialComplex (Fin n)),
        TriangulationB.Orientation K.stdTriangulation 4 :=
  rfl

end Published2.Links.DouglasReutter
