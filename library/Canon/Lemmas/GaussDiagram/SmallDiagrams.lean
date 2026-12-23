/-
Gauss diagrams with at most three arrows, as examples.
-/
import Canon.GaussDiagram.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod

/-!
# Small Gauss diagrams

Curls, diagrams of two circles with one or two arrows between them, and the classical and virtual
trefoils.
-/

namespace GaussDiagramB.SmallDiagrams

/-- One arrow with both ends on one circle: a curl. -/
abbrev kink (u : ℤˣ) : GaussDiagramB 1 where
  arrows := 1
  circle := fun _ => (([(0, false), (0, true)] : List (Fin 1 × Bool)) : Cycle (Fin 1 × Bool))
  nodup := fun _ => by decide
  mem_iff := by decide
  sign := fun _ => u

/-- One arrow from one circle to another: the virtual Hopf link. -/
abbrev virtualHopf (u : ℤˣ) : GaussDiagramB 2 where
  arrows := 1
  circle := ![(([(0, false)] : List (Fin 1 × Bool)) : Cycle (Fin 1 × Bool)),
    (([(0, true)] : List (Fin 1 × Bool)) : Cycle (Fin 1 × Bool))]
  nodup := by decide
  mem_iff := by decide
  sign := fun _ => u

/-- Two arrows from one circle to another, with the given signs. -/
abbrev overTwice (u v : ℤˣ) : GaussDiagramB 2 where
  arrows := 2
  circle := ![(([(0, false), (1, false)] : List (Fin 2 × Bool)) : Cycle (Fin 2 × Bool)),
    (([(1, true), (0, true)] : List (Fin 2 × Bool)) : Cycle (Fin 2 × Bool))]
  nodup := by decide
  mem_iff := by decide
  sign := ![u, v]

/-- One arrow in each direction between two circles, with the given signs. -/
abbrev linked (u v : ℤˣ) : GaussDiagramB 2 where
  arrows := 2
  circle := ![(([(0, false), (1, true)] : List (Fin 2 × Bool)) : Cycle (Fin 2 × Bool)),
    (([(1, false), (0, true)] : List (Fin 2 × Bool)) : Cycle (Fin 2 × Bool))]
  nodup := by decide
  mem_iff := by decide
  sign := ![u, v]

/-- The virtual trefoil `O1 O2 U1 U2`. -/
abbrev virtualTrefoil : GaussDiagramB 1 where
  arrows := 2
  circle := fun _ =>
    (([(0, false), (1, false), (0, true), (1, true)] : List (Fin 2 × Bool)) :
      Cycle (Fin 2 × Bool))
  nodup := fun _ => by decide
  mem_iff := by decide
  sign := fun _ => 1

/-- The classical trefoil `O1 U2 O3 U1 O2 U3`. -/
abbrev trefoil : GaussDiagramB 1 where
  arrows := 3
  circle := fun _ =>
    (([(0, false), (1, true), (2, false), (0, true), (1, false), (2, true)] :
      List (Fin 3 × Bool)) : Cycle (Fin 3 × Bool))
  nodup := fun _ => by decide
  mem_iff := by decide
  sign := fun _ => 1

end GaussDiagramB.SmallDiagrams
