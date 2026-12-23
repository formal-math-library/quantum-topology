/-
The homeomorphism of the plane that glues the exterior of a plat.
-/
import Canon.Lemmas.Braid.PlatExterior.Model
import Canon.Published3.Braid.PlatExterior

/-!
# The homeomorphism of a braid word in the exterior of a plat

`Braid.PlatExterior.twistHomeo` reads a braid word from the bottom to the top,
`Published3.braidHomeo` reads it from the top to the bottom.  So the two homeomorphisms of the
plane agree after the word is reversed.
-/

namespace Published3.Links.PlatHomeo

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The homeomorphism of a word read upwards is that of the reversed word read downwards. -/
theorem twistHomeo_eq_braidHomeo_reverse :
    Braid.PlatExterior.twistHomeo w = Published3.braidHomeo w.reverse :=
  Homeomorph.ext fun _ => rfl

/-- The homeomorphism of a word read downwards is that of the reversed word read upwards. -/
theorem braidHomeo_eq_twistHomeo_reverse :
    Published3.braidHomeo w = Braid.PlatExterior.twistHomeo w.reverse := by
  rw [twistHomeo_eq_braidHomeo_reverse, List.reverse_reverse]

end Published3.Links.PlatHomeo
