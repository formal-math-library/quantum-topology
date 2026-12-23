import Canon.Lemmas.Links3.Proofs.Topology.AmbientIsotopy
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RealisesTransport

/-!
# The end of an ambient isotopy of space

The proofs on links and claspers in `ℝ³` use the diffeomorphism at the end of an ambient isotopy.  It
is the stage at the time `1` of the official ambient isotopy.

## Main result

* `Published2.Links.SpaceIsotopy.endDiffeomorph_eq`
-/

namespace Published2.Links.SpaceIsotopy

/-- For every ambient isotopy of `ℝ³` the diffeomorphism at its end is the official stage at the
time `1`. -/
theorem endDiffeomorph_eq (ψ : Canon.AmbientIsotopy) :
    ψ.endDiffeomorph = (Published3.Links.AmbientIsotopy.official ψ).stage 1 :=
  Diffeomorph.ext fun _ => rfl

end Published2.Links.SpaceIsotopy
