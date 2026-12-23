/-
The stabiliser of the surface word, in the proofs and officially.
-/
import Canon.Lemmas.GroupTheory.SurfaceWordAutomorphisms
import Canon.Lemmas.Links2.SurfaceWord.Twists

/-!
# The stabiliser of the surface word

## Main definitions

* `Published2.Links.SurfaceWord.stabilizerEquiv g`: the isomorphism of the stabilisers.

## Main results

* `Published2.Links.SurfaceWord.surfaceRelator_eq`: the surface words are equal.
* `Published2.Links.SurfaceWord.wordStabilizer_eq`: the stabilisers are the same group.
-/

open Published2.SurfaceWord
open Surface.Johnson (wordStabilizer)

namespace Published2.Links.SurfaceWord

variable {g : ℕ}

/-- The surface words are equal. -/
theorem surfaceRelator_eq : Surface.surfaceRelator g = SurfaceGroup.relator g :=
  rfl

/-- **The stabilisers of the surface word** are the same group of automorphisms, for every genus. -/
theorem wordStabilizer_eq : wordStabilizer g = stabilizer g :=
  rfl

variable (g) in
/-- The isomorphism of the stabilisers of the surface word. -/
def stabilizerEquiv : wordStabilizer g ≃* stabilizer g :=
  MulEquiv.subgroupCongr wordStabilizer_eq

/-- The underlying automorphism. -/
@[simp]
theorem coe_stabilizerEquiv (φ : wordStabilizer g) : (stabilizerEquiv g φ).1 = φ.1 :=
  rfl

end Published2.Links.SurfaceWord
