/-
The image of a knot.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The image of a knot

The image of a knot of `ℝ³` is the image of its only component
(`Knot.carrier_eq_range_of_knot`).
-/

open Set
open scoped Manifold

namespace Knot

/-- The image of a knot is the image of its only component. -/
theorem carrier_eq_range_of_knot
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.carrier = range (K 0) := by
  ext x
  simp only [Link.carrier, mem_iUnion, mem_range]
  exact ⟨fun ⟨i, t, h⟩ => ⟨t, by rw [← h, Subsingleton.elim i 0]⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩

end Knot
