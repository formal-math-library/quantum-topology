/-
The Euler characteristic of a compact surface of finite type.
-/
import Canon.Lemmas.Surface.EulerType

/-!
# The Euler characteristic of a surface of finite type

A space of type `(g, n, 0)` is homeomorphic to a smooth surface with collared boundary, and that
surface is homotopy equivalent to its interior.  So its Euler characteristic is `2 - 2 g - n`.

## Main results

* `FurtherProofs.ExoticSurfaces.eulerCharacteristic_eq_of_isOfType`
-/

open AlgebraicTopology
open scoped Manifold

namespace FurtherProofs.ExoticSurfaces

/-- The Euler characteristic of a space of type `(g, n, 0)` is `2 - 2 g - n`. -/
theorem eulerCharacteristic_eq_of_isOfType {T : Type} [TopologicalSpace T] {g n : ℕ}
    (hT : Surface.IsOfType T g n 0) : eulerCharacteristic T = 2 - 2 * g - n := by
  obtain ⟨W, -, -, ⟨e⟩⟩ := hT.exists_bordism_tensorPow
  obtain ⟨i, -, -⟩ := Manifold.exists_homotopyEquiv_interior (J := 𝓡∂ 2) (F := W.carrier)
  have h : Surface.IsOfType ((𝓡∂ 2).interior W.carrier) g 0 n :=
    (hT.of_homeomorph e.symm).interior (𝓡∂ 2) (by simp)
  rw [← eulerCharacteristic_eq_of_homeomorph e, ← eulerCharacteristic_eq_of_homotopyEquiv i,
    h.eulerCharacteristic_eq_of_punctured]

end FurtherProofs.ExoticSurfaces
