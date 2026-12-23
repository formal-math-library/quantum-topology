import Canon.Lemmas.HeegaardFloer.FirstPower
import Canon.Published3.HeegaardFloer.SymmetricProductOne

/-!
# The first symmetric product of a Riemann surface

The proofs identify the first symmetric product of a Riemann surface `S` with the maps from a set
with one element to `S`.  Such a map is a point of `S`, and the identification is the official one,
`Published3.symmetricProductOne`.

## Main results

* `Published3.Links.symmDiffeomorph_apply`: the two biholomorphic maps agree.
-/

namespace Published3.Links

attribute [local instance] HeegaardFloer.FirstPower.chartedSpace

/-- **The first symmetric product**: the map from the first power of a Riemann surface to its first
symmetric product is the official identification of the surface with the symmetric product. -/
theorem symmDiffeomorph_apply {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] (p : Fin 1 → S) :
    HeegaardFloer.FirstPower.symmDiffeomorph S p = symmetricProductOne S (p 0) :=
  congrArg (HeegaardFloer.FirstPower.symmDiffeomorph S)
    (funext fun i => congrArg p (Subsingleton.elim i 0))

end Published3.Links
