import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.StandardPlanes

/-!
# The half turn of two planes as a path

The half turn of two planes is an isotopy of embeddings, and also a path of morphisms between
families of planes.

## Main results

* `Published2.Links.FactorizationHomology.planesHalfTurnPath_apply`
-/

universe u

open unitInterval

namespace Published2.Links.FactorizationHomology

open _root_.FactorizationHomology

/-- **The half turns of two planes agree.** At every time the morphism on the path
`FactorizationHomology.Bridge.planesHalfTurnPath` is that of the embedding in the isotopy
`FactorizationHomology.Disk2Op.braidIsotopy`. -/
theorem planesHalfTurnPath_apply (t : I) :
    Bridge.planesHalfTurnPath.{u} t = (Disk2Op.braidIsotopy t).toHom :=
  rfl

end Published2.Links.FactorizationHomology
