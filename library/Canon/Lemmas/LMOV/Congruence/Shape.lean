/-
The shapes of the standard tableaux of one size.
-/
import Canon.Lemmas.LMOV.Expansion
import Canon.Lemmas.Young.Reading

/-!
# Shapes of standard tableaux

## Main results

* `LMOV.Congruence.image_shape_eq_diagramsOfSize`: the shapes are the diagrams of the size.
-/

open Finset YoungDiagram

namespace LMOV.Congruence

/-- The shapes of the standard tableaux are the diagrams of the size. -/
theorem image_shape_eq_diagramsOfSize [DecidableEq YoungDiagram] (m : ℕ) :
    (Finset.univ : Finset (Std m)).image Std.shape = diagramsOfSize m := by
  ext A
  simp only [mem_image, Finset.mem_univ, true_and, mem_diagramsOfSize]
  refine ⟨fun ⟨U, hU⟩ => hU ▸ Std.card_shape U, fun hA => ?_⟩
  obtain ⟨V, hV, -⟩ := exists_std_rowReading A hA
  exact ⟨V, hV⟩

end LMOV.Congruence
