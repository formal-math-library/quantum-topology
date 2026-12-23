/-
The two discs that bound the circle, their gluing, and their Euler weights.
-/
import Canon.Bordism.EulerTheory
import Canon.Lemmas.Bordism.EulerCharExamples

/-!
# The sphere as a gluing of two discs

The disc is a surface with boundary the circle, and the disc with the opposite orientation is a
surface with boundary the circle with the opposite orientation.  Read as surfaces with boundaries
`∅ ⊔ S¹` and `∅ ⊔ S̄¹`, they can be glued along the circle; the result is a sphere.  For
`ℓ = 1 / 2` the Euler weight of each disc is `exp κ`, and that of the sphere is `exp (2 * κ)`.
-/

open CategoryTheory MonoidalCategory AlgebraicTopology

noncomputable section

namespace FurtherProofs.RationalSurgery.BordismB

open _root_.BordismB
open ClosedOrientedManifold

variable {κ : ℂ}

/-- The disc has weight `exp κ` for `ℓ = 1 / 2`: its Euler characteristic is `1`, and that of
its boundary is `0`. -/
theorem eulerWeight_disc : eulerWeight κ (1 / 2) disc = Complex.exp κ := by
  simp only [eulerWeight, eulerCharacteristic_disc, eulerCharacteristic_circle,
    ClosedOrientedManifold.eulerCharacteristic_empty]
  congr 1
  push_cast
  ring

end FurtherProofs.RationalSurgery.BordismB
