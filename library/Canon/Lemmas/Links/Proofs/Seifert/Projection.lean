import Canon.Lemmas.Manifold3.SeifertFibred.Base
import Canon.Published.Seifert.BaseSpace

/-!
# The projection of a Seifert fibred space to its base

Collapsing each fibre of a Seifert fibration `S` of `M` to a point gives the base
`Published.Seifert.BaseSpace S` with the projection `Published.Seifert.projection S`.  The map
`Manifold3.SeifertFibration.fibreMk` sends a point of `M` to its fibre, in the quotient space of `M`
by the partition into fibres.  The two maps agree.

## Main results

* `Published.Links.SeifertProjection.baseHomeo`: the two spaces of fibres are homeomorphic.
* `Published.Links.SeifertProjection.projection_eq`: under this homeomorphism, the two projections
  agree.
-/

namespace Published.Links.SeifertProjection

open Manifold3

variable {M : Type*} [TopologicalSpace M] (S : SeifertFibration M)

/-- The base of a Seifert fibration is the quotient space by the partition into fibres. -/
def baseHomeo : Seifert.BaseSpace S ≃ₜ Quotient S.fibres :=
  Homeomorph.refl _

/-- **The projection to the base.** The projection `Published.Seifert.projection` of a Seifert
fibred space to its base is the map `Manifold3.SeifertFibration.fibreMk` to the space of fibres. -/
theorem projection_eq : baseHomeo S ∘ Seifert.projection S = S.fibreMk :=
  rfl

/-- The homeomorphism of the two spaces of fibres is the only map that carries one projection to the
other. -/
theorem eq_baseHomeo {f : Seifert.BaseSpace S → Quotient S.fibres}
    (hf : f ∘ Seifert.projection S = S.fibreMk) : f = baseHomeo S :=
  funext fun b => Quotient.inductionOn b fun x => congrFun hf x

end Published.Links.SeifertProjection
