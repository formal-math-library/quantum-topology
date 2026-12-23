import Canon.Algebra.Lie.Bialgebra.Defs
import Canon.Lemmas.Quantization.DrinfeldYetter.Enveloping
import Mathlib.Algebra.Lie.Derivation.Basic

/-!
# The map to a Lie algebra's tensor square given by a tensor

For a Lie algebra `g` and a tensor `t ∈ g ⊗ g`, the map `x ↦ -x · t` of `LieBialgebra.adTo` is the
inner derivation of `-t` for the adjoint action of `g` on `g ⊗ g`, and the coboundary cobracket of
`-t`.

## Main results

* `Published.Links.LieBialgebra.adTo_eq_inner`: the map is an inner derivation.
* `Published.Links.LieBialgebra.adTo_eq_coboundaryCobracket`: the map is a coboundary cobracket.
-/

open TensorProduct

namespace Published.Links.LieBialgebra

variable {k g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]

/-- The map `LieBialgebra.adTo t`, which sends `x` to `-x · t`, is Mathlib's inner derivation
`LieDerivation.inner` of `-t`, where the Lie algebra acts on its tensor square by the adjoint
action. -/
theorem adTo_eq_inner (t : g ⊗[k] g) :
    _root_.LieBialgebra.adTo t = (LieDerivation.inner k g (g ⊗[k] g) (-t)).toLinearMap := by
  ext x
  rw [_root_.LieBialgebra.adTo_apply]
  exact (lie_neg x t).symm

/-- The map `LieBialgebra.adTo t`, which sends `x` to `-x · t`, is the coboundary cobracket
`LieAlgebra.coboundaryCobracket` of `-t`. -/
theorem adTo_eq_coboundaryCobracket (t : g ⊗[k] g) :
    _root_.LieBialgebra.adTo t = LieAlgebra.coboundaryCobracket k (-t) := by
  ext x
  rw [_root_.LieBialgebra.adTo_apply, LieAlgebra.coboundaryCobracket_apply, lie_neg]

end Published.Links.LieBialgebra
