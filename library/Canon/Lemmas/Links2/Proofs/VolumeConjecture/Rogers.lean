/-
The Rogers dilogarithm of a flattening of the proofs, and the official one.
-/
import Canon.FiniteTypeFoundations.ComplexVolume
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Rogers

/-!
# The extended Rogers dilogarithm of a flattening

`VolumeConjecture.Expansion.rogersTerm F` is a complex number, the official
`FiniteTypeFoundations.extendedRogers F` a number modulo `π²`. The second is the class of the first,
for every flattening.

## Main statement

* `Published2.Links.VolumeConjecture.extendedRogers_eq_mk_rogersTerm`
-/

open VolumeConjecture.Expansion (rogersTerm)
open scoped Real

namespace Published2.Links.VolumeConjecture

/-- **The Rogers dilogarithms agree.** The official extended Rogers dilogarithm of a flattening is
the class modulo `π²` of the number that the proofs assign to it. -/
theorem extendedRogers_eq_mk_rogersTerm (F : FlattenedBloch.Flattening) :
    FiniteTypeFoundations.extendedRogers F =
      (rogersTerm F : ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2)) := by
  rw [FiniteTypeFoundations.extendedRogers, rogersTerm, add_comm (_ * _) (_ * _)]

end Published2.Links.VolumeConjecture
