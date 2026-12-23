/-
The mirror image of an ambient isotopy of space in its two versions.
-/
import Canon.Lemmas.Links3.Proofs.Topology.AmbientIsotopy
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Published3.Topology.AmbientIsotopyMirror

/-!
# The mirror image of an ambient isotopy

Both versions of the mirror image of an ambient isotopy of `ℝ³` conjugate it by the reflection
`(x, y, z) ↦ (x, y, -z)`.
-/

namespace Published3.Links.AmbientIsotopy

/-- **The mirror image of an ambient isotopy** is the same in both versions. -/
theorem official_mirror (ψ : Canon.AmbientIsotopy) : official ψ.mirror = (official ψ).mirror :=
  Published2.AmbientIsotopy.ext_stage fun _ _ => rfl

end Published3.Links.AmbientIsotopy
