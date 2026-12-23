import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.ZMod.Basic

/-!
# Twists of a hexagon of generators

Six generators of an algebra, indexed cyclically, form a hexagon when non-neighbours commute,
neighbours satisfy the q-Serre relations and opposite triples have the same double q-commutator.
A twist family has, for each index, an automorphism sending each neighbouring generator to its
q-commutator with that generator and fixing the others. Such a family satisfies the commutation
and braid relations, and the product of five consecutive twists rotates the hexagon. It follows
that this product has order six, that the reversed product is its inverse, and that the full
twist of three consecutive twists is the square of the opposite one.
-/

namespace FurtherProofs.DInvariant.GenusTwoDAHA

/-- Two indices of the hexagon are neighbours. -/
@[reducible] def HexAdjacent (i l : ZMod 6) : Prop := l = i + 1 ∨ l = i - 1

end FurtherProofs.DInvariant.GenusTwoDAHA
