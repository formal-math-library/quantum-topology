/-
The compact complement of a link does not depend on the tubular neighbourhood.
-/
import Canon.Knot.CompactComplement
import Canon.Lemmas.Knot.TubeUnique

/-!
# Uniqueness of the compact complement

Tubular neighbourhoods of a link are unique up to a homeomorphism of the sphere, and so is the
compact complement.

## Main result

* `Knot.Link.IsCompactComplement.nonempty_homeomorph`
-/

open scoped Manifold
open Metric

/-- **The compact complement of a link is unique up to homeomorphism**, whatever tubular
neighbourhoods are chosen. -/
theorem Knot.Link.IsCompactComplement.nonempty_homeomorph {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {X Y : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hX : L.IsCompactComplement X)
    (hY : L.IsCompactComplement Y) : Nonempty (X ≃ₜ Y) := by
  obtain ⟨S, rfl⟩ := hX
  obtain ⟨T, rfl⟩ := hY
  exact S.nonempty_homeomorph_exterior T
