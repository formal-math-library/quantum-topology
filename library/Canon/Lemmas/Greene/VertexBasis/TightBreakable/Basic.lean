/-
Decorations of negated vectors.
-/
import Canon.Lemmas.Greene.VertexBasis.Standard

/-!
# Negated vectors in a vertex basis

Vertex bases of the families with a breakable tight vector have runs of negated standard vectors.

## Main statements

* `Greene.decoration_map_neg`: their decoration.
-/

namespace Greene

open Matrix

variable {n : ℕ}

/-- The decoration of the negatives. -/
theorem decoration_map_neg (l : List (Fin (n + 1) → ℤ)) :
    decoration (l.map (-·)) = (decoration l).map fun y => (y.1, -y.2) := by
  simp [decoration, Function.comp_def]

end Greene
