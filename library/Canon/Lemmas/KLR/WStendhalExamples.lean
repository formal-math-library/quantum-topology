/-
Examples of arrangements of strands, after Webster, Knot invariants and higher representation
theory, §6.1.
-/
import Canon.KLR.TensorProductAlgebra

/-!
# Arrangements of strands for the examples of diagrams with crossing red strands

## Main definitions

* `KLR.WStendhalExamples.bare`: no black strand.
* `KLR.WStendhalExamples.middle`: one black strand between two red strands.
* `KLR.WStendhalExamples.last`: one black strand on the right of all red strands.
-/

universe u

namespace KLR.WStendhalExamples

variable {I : Type u} {l : ℕ}

/-- The triple without black strands. -/
def bare (lam : Fin l → I → ℕ) : StendhalTriple lam (0 : Multiset I) where
  seq := ⟨fun a => absurd a.isLt (by simp), rfl⟩
  kappa := ⟨fun _ => ⟨0, by simp⟩, fun _ _ _ => le_rfl⟩

/-- One black strand on the right of all red strands. -/
def last (lam : Fin l → I → ℕ) (i : I) : StendhalTriple lam ({i} : Multiset I) where
  seq := ⟨fun _ => i, rfl⟩
  kappa := ⟨fun _ => ⟨0, by simp⟩, fun _ _ _ => le_rfl⟩

/-- One black strand between two red strands. -/
def middle (lam : Fin 2 → I → ℕ) (i : I) : StendhalTriple lam ({i} : Multiset I) where
  seq := ⟨fun _ => i, rfl⟩
  kappa := ⟨fun m => ⟨m, m.isLt⟩, fun _ _ h => h⟩

end KLR.WStendhalExamples
