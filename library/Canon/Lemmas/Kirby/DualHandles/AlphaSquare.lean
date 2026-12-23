/-
The inscribed square.
-/
import Canon.Lemmas.Kirby.DualHandles.NormalData
import Canon.Lemmas.Kirby.DualHandles.SquareAngle

/-!
# The inscribed square

## Main results

* `Kirby.DualHandles.map_alphaSquare`
-/

open PolyLink Real Function Set
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace Kirby.DualHandles

/-- The inscribed square of integers is the one of reals. -/
theorem map_alphaSquare :
    alphaSquare.map intPoint =
      [circlePt 0, circlePt (π / 2), circlePt π, circlePt (3 * π / 2)] := by
  have h3c : cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π + π / 2 by ring, cos_add_pi_div_two]; simp
  have h3s : sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π + π / 2 by ring, sin_add_pi_div_two]; simp
  simp only [alphaSquare, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine PolyLink.ext3 ?_ ?_ ?_ <;> simp [intPoint, h3c, h3s]

end Kirby.DualHandles

end
