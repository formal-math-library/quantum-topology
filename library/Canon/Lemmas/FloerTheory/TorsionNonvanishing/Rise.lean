/-
Generators with a point on the rising piece of one wound circle.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Windings

/-!
# The two types of generators

A generator of a winding has a point on the rising piece of the wound circle `i`, or else it has
one on another piece or in no dual band: the two types of the step in the direction `i`.

## Main definitions

* `FloerTheory.TorsionNonvanishing.WindFrame.IsRisenAt`: a point is on the rising piece.
-/

open Set HeegaardFloer

noncomputable section

namespace FloerTheory.TorsionNonvanishing.WindFrame

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {d k : ℕ} (F : WindFrame X d k)

/-- One of the points of `y` is on the rising piece of the wound circle `i`, at the wound angle. -/
def IsRisenAt (n : ℤ) (h : Fin d → ℝ → ℝ) (i : Fin k) (y : SymmetricProductSpace X d) : Prop :=
  ∃ v : Fin d → X, SymmetricProductSpace.mk v = y ∧
    ∃ t ∈ Icc (-17 / 20 : ℝ) (-13 / 20), ∃ j, v j = F.dual i (F.windAngle n h i t, t)

end FloerTheory.TorsionNonvanishing.WindFrame
