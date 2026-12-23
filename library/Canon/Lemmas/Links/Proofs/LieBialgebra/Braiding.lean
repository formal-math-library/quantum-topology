/-
The braiding of Drinfeld–Yetter modules with two conventions of sign.
-/
import Canon.Lemmas.Links.Proofs.LieBialgebra.DrinfeldYetter
import Canon.Lemmas.Quantization.DrinfeldYetter.Constraints
import Canon.Published.LieBialgebra.Constraints

/-!
# The braiding of Drinfeld–Yetter modules, in two forms

The correspondence `Published.Links.DrinfeldYetter.equiv` between the Drinfeld–Yetter modules
`Published.LieBialgebra.DrinfeldYetterModule` and the dimodules `LieBialgebra.Dimodule` keeps the
infinitesimal braiding. So it keeps the braiding of the Drinfeld category and its inverse, which are
series of linear maps in a formal variable.

## Main results

* `Published.Links.DrinfeldYetter.braidHom_eq`: the braiding.
* `Published.Links.DrinfeldYetter.braidInv_eq`: the inverse of the braiding.
-/

open TensorProduct LieBialgebra

universe u v w w'

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace Published.Links.DrinfeldYetter

open Published.LieBialgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {L : LieBialgebra k g} {V : Type w} [AddCommGroup V] [Module k V] {W : Type w'} [AddCommGroup W]
  [Module k W] [LieRingModule g V] [LieModule k g V] [LieRingModule g W] [LieModule k g W]

/-- **The braiding of Drinfeld–Yetter modules.** The series `LieBialgebra.Dimodule.braidSeries` is
`Published.LieBialgebra.DrinfeldYetterModule.braidHom`, over the Lie bialgebra with the opposite
cobracket. -/
theorem braidHom_eq (M : DrinfeldYetterModule (opposite L) V)
    (N : DrinfeldYetterModule (opposite L) W) :
    M.braidHom N =
      Dimodule.braidSeries (equiv L V ⟨_, ‹_›, M⟩) (equiv L W ⟨_, ‹_›, N⟩) := by
  rw [DrinfeldYetterModule.braidHom, casimir_eq]
  rfl

/-- **The inverse braiding of Drinfeld–Yetter modules.** The series
`LieBialgebra.Dimodule.braidInvSeries` is `Published.LieBialgebra.DrinfeldYetterModule.braidInv`,
over the Lie bialgebra with the opposite cobracket. -/
theorem braidInv_eq (M : DrinfeldYetterModule (opposite L) V)
    (N : DrinfeldYetterModule (opposite L) W) :
    M.braidInv N =
      Dimodule.braidInvSeries (equiv L V ⟨_, ‹_›, M⟩) (equiv L W ⟨_, ‹_›, N⟩) := by
  rw [DrinfeldYetterModule.braidInv, casimir_eq]
  rfl

end Published.Links.DrinfeldYetter
