/-
Relabelled oriented tangle diagrams have equivalent dart wiring complexes.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.MultiContract
import Canon.Lemmas.KhovanovRozansky.Moves.Relabel
import Canon.Lemmas.Tangle.CodeMoves

/-!
# The complex of a relabelled diagram

Two oriented tangle diagrams that differ by a relabelling (`TangleB.RawPD.IsoCarrying`: a bijection
of the crossings with a rotation of the four ends at each crossing, the end points being kept,
which carries arcs, strands in front and directions to each other) have equivalent complexes of
their dart wirings
(`KhovanovRozansky.WiringCalculus.complexEquiv_dartComplex_of_isoCarrying`): the relabelling is a
bijection of the darts which carries one dart wiring to the other, up to the order of the
factors.  The calculus of wirings is taken as a hypothesis; its renaming of the variables by a
bijection and its reordering of the factors are used.
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {a b : ℕ} {n : ℕ}

/-- The map of the darts given by a bijection of the crossings and rotations at the crossings is
the underlying map of the bijection `dartEquiv` of the darts. -/
theorem dartMap_eq_dartEquiv {D D' : TangleB.RawPD a b} (e : D.Crossing ≃ D'.Crossing)
    (r : D.Crossing → ZMod 4) (d : D.Dart) : TangleB.RawPD.dartMap e r d = dartEquiv e r d := by
  cases d <;> rfl

/-- **Relabelled diagrams have equivalent dart wiring complexes**, given the calculus of
wirings. -/
theorem WiringCalculus.complexEquiv_dartComplex_of_isoCarrying (C : WiringCalculus n)
    {D D' : TangleB.RawPD a b} (o : D.Orientation) (o' : D'.Orientation)
    (h : D.IsoCarrying D' o.out o'.out) (ε : Fin a ⊕ Fin b → Bool) :
    ComplexEquiv (Raw.dartComplex n D o ε) (Raw.dartComplex n D' o' ε) := by
  obtain ⟨hloops, e, r, hedge, hover, hout⟩ := h
  simp only [dartMap_eq_dartEquiv] at hedge hout
  exact complexEquiv_dartComplex_of_relabel o o' e r n hloops hedge hover hout ε
    (fun g l f w => C.mapEquiv g l f w) (fun h f w => C.perm h f w)

end KhovanovRozansky
