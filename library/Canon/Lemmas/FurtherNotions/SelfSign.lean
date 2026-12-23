/-
The crossings of a component with itself in its self-writhe.
-/
import Canon.Kontsevich.Combinatorial.Diagram

/-!
# The sign of a crossing of a component with itself

* `Kontsevich.ParenthesizedDiagram.selfSign_crossing`: its contribution to the self-writhe.
-/

namespace Kontsevich.ParenthesizedDiagram

/-- A crossing contributes its sign to the self-writhe of a component that contains both its
strands. -/
theorem selfSign_crossing {k : ℕ} {D : ParenthesizedDiagram k} {c : Fin k} {j i : ℕ} {pos : Bool}
    {t : FreeMagma Unit} {hi : i < t.length} (h : (j, i) ∈ D.walk c)
    (h' : (j, i + 1) ∈ D.walk c) :
    D.selfSign c j (.crossing pos t i (hi := hi)) =
      (if pos then 1 else -1) * if D.isUp (j, i) = D.isUp (j, i + 1) then 1 else -1 := by
  simp only [selfSign, if_pos (And.intro h h')]

end Kontsevich.ParenthesizedDiagram
