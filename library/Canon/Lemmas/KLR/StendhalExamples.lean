import Canon.KLR.StendhalBlocks
import Mathlib.Data.Fin.VecNotation

/-!
# Small Stendhal triples

Everything here is a helper; no notion of the library is defined in this file.

Three arrangements of strands on a horizontal line that serve as examples: two black strands
without red strands, three black strands with the same label without red strands, and one red
strand between two black strands.
-/

universe u

namespace KLR

namespace StendhalTriple

variable {I : Type u}

/-- The triple without red strands and with two black strands, labelled `i` and `j` from the
left. -/
def pair (lam : Fin 0 → I → ℕ) (i j : I) : StendhalTriple lam ({i, j} : Multiset I) :=
  ⟨⟨![i, j], rfl⟩, ⟨fun m => m.elim0, fun m => m.elim0⟩⟩

/-- The triple without red strands and with three black strands with the same label `i`. -/
def triad (lam : Fin 0 → I → ℕ) (i : I) : StendhalTriple lam ({i, i, i} : Multiset I) :=
  ⟨⟨fun _ => i, rfl⟩, ⟨fun m => m.elim0, fun m => m.elim0⟩⟩

/-- The triple with one red strand between two black strands, labelled `i` on its left and `j`
on its right. -/
def between (lam : Fin 1 → I → ℕ) (i j : I) : StendhalTriple lam ({i, j} : Multiset I) :=
  ⟨⟨![i, j], rfl⟩, ⟨fun _ => 1, fun _ _ _ => le_rfl⟩⟩

/-- The first pair of neighbouring positions among two black strands. -/
def pos₀ (i j : I) : Fin (Multiset.card ({i, j} : Multiset I) - 1) := ⟨0, Nat.zero_lt_one⟩

/-- The position of the only black strand. -/
def solo (i : I) : Fin (Multiset.card ({i} : Multiset I)) := ⟨0, Nat.zero_lt_one⟩

/-- The position of the left one of two black strands. -/
def fst (i j : I) : Fin (Multiset.card ({i, j} : Multiset I)) := ⟨0, Nat.zero_lt_two⟩

/-- The last of three black strands. -/
def last (i : I) : Fin (Multiset.card ({i, i, i} : Multiset I)) := ⟨2, Nat.lt_succ_self 2⟩

/-- The two pairs of neighbouring positions among three black strands. -/
def tri (i : I) (a : Fin 2) : Fin (Multiset.card ({i, i, i} : Multiset I) - 1) := a

/-- Exchanging two strands with the same label does not change the triple of three equal
strands. -/
theorem triad_swap (lam : Fin 0 → I → ℕ) (i : I) (a : Fin 2) :
    (triad lam i).swap (tri i a) = triad lam i :=
  rfl

end StendhalTriple

end KLR
