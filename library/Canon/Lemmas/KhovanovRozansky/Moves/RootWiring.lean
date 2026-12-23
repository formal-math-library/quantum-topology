/-
The root wiring of an oriented tangle diagram: one variable for every end point and for every
segment between two crossings.
-/
import Canon.Lemmas.KhovanovRozansky.Wiring

/-!
# The root wiring of an oriented tangle diagram

The complex of a marked oriented tangle diagram does not depend on the marks.  To compare the
wirings of two markings, and the wiring on the darts, all of them are contracted onto one wiring
with as few variables as possible: a variable for every end point of the diagram and a variable
for every segment that joins two crossings.

* `KhovanovRozansky.IsRootDart D o d`: the dart `d` is an end point, or the segment at `d` joins
  two crossings and starts at `d`.
* `KhovanovRozansky.rootDart D o d`: the root dart of the segment at `d`: the end point of the
  segment if it has one (the dart `d` itself if `d` is an end point), else its starting dart.
* `KhovanovRozansky.rootCodes D o`: the root wiring: every crossing at the root darts of its four
  darts, an arc for every segment that joins two end points, and the circles.
* `KhovanovRozansky.rootComplex n D o ε`: the complex of the root wiring.
* `KhovanovRozansky.contractRemoved r p`: of the two ends of the pair `p`, the one of larger rank.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {ι : Type}

/-- Of the two ends of an arc from `p.1` to `p.2`, the one that disappears when the arc is
contracted: the end of larger rank `r`. -/
def contractRemoved (r : ι → ℕ) (p : ι × ι) : ι :=
  if r p.1 < r p.2 then p.2 else p.1

section

variable {a b : ℕ} (D : TangleB.PD a b) (o : D.Orientation)

/-- A root dart of an oriented diagram: an end point of the diagram, or the dart at which a
segment between two crossings starts. -/
def IsRootDart (d : D.Dart) : Prop :=
  d.isLeft = false ∨ (o.out d = true ∧ (D.edge d).isLeft = true)

/-- Whether a dart is a root dart is decidable. -/
instance : DecidablePred (IsRootDart D o) := fun d =>
  inferInstanceAs (Decidable (d.isLeft = false ∨ (o.out d = true ∧ (D.edge d).isLeft = true)))

/-- The root darts of an oriented diagram: the variables of its root wiring. -/
abbrev RootDart : Type :=
  {d : D.Dart // IsRootDart D o d}

/-- The root dart of the segment at the dart `d`: an end point `d` is its own root dart; the root
dart of an end at a crossing is the end point of its segment, if the segment has one, and else
the dart at which the segment starts. -/
def rootDart (d : D.Dart) : RootDart D o :=
  if h : d.isLeft = false then ⟨d, Or.inl h⟩
  else if h' : (D.edge d).isLeft = false then ⟨D.edge d, Or.inl h'⟩
  else if ho : o.out d = true then ⟨d, Or.inr ⟨ho, by simpa using h'⟩⟩
  else ⟨D.edge d, Or.inr ⟨by rw [o.out_edge]; simpa using ho, by rw [D.edge_edge]; simpa using h⟩⟩

/-- The end point `p` as a root dart. -/
def rootBoundary (p : Fin a ⊕ Fin b) : RootDart D o :=
  ⟨Sum.inr p, Or.inl rfl⟩

/-- The root wiring of an oriented diagram: the code of every crossing at the root darts of its
four darts, an arc for every segment that joins two end points of the diagram, and a circle for
every component without crossings. -/
def rootCodes : List (PieceCode (RootDart D o)) :=
  ((List.finRange D.numCrossings).map fun c => (crossingCode D o c).map (rootDart D o)) ++
    (((allDarts D).filter fun d => o.out d && (!d.isLeft && !(D.edge d).isLeft)).map fun d =>
      PieceCode.arc (rootDart D o d) (rootDart D o (D.edge d))) ++
    List.replicate D.loops .circle

end

/-- The complex of the root wiring of an oriented diagram, over the polynomial ring in the end
points. -/
noncomputable def rootComplex {a b : ℕ} (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (ε : Fin a ⊕ Fin b → Bool) :
    CochainComplex (GradedFactorization (Fin a ⊕ Fin b) n (boundaryPotential n ε)) ℤ :=
  wiringComplex n (rootCodes D o) (rootBoundary D o) (boundaryPotential n ε)

end KhovanovRozansky
