/-
The vector product of three-space.
-/
import Canon.Lemmas.Manifold.TranslationFilling
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.MaurerCartan

/-!
# The vector product

## Main definition

* `FurtherProofs.KuperbergFramed.vecCross`: the vector product.

## Main result

* `FurtherProofs.KuperbergFramed.inner_vecCross_self`: its length.
-/

open Manifold Manifold3.KKT TranslationFilling

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The vector product of three-space. -/
def vecCross (n a : VecThree) : VecThree :=
  !₂[n 1 * a 2 - n 2 * a 1, n 2 * a 0 - n 0 * a 2, n 0 * a 1 - n 1 * a 0]

theorem inner_vecCross_self (n a : VecThree) : inner ℝ (vecCross n a) (vecCross n a) =
    inner ℝ n n * inner ℝ a a - inner ℝ n a ^ 2 := by
  simp only [inner_three, vecCross, Matrix.cons_val]
  ring

end FurtherProofs.KuperbergFramed
