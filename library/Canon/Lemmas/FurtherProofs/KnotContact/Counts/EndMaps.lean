/-
The discs with given ends as maps of the open half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Slices
import Canon.Lemmas.FurtherProofs.KnotContact.Data

/-!
# Discs with given ends

The discs of every kind with one word and one exponent are among the discs with given cylinders at
their ends, and near one of them there are no others.  So slices for the symmetries, directions and
limits need to be known for discs with given ends alone.

## Main definitions

* `KnotContact.endMaps L J c e`: the discs with given ends.
* `KnotContact.IsOpenPart S A B`: parts of a set of maps that contain all near maps.
-/

open Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact

/-- The discs for `J` with boundary on `L` that tend to the cylinders `c` at infinity and `e i` at
the finite punctures, as maps of the open half plane. -/
def endMaps (L : Set Phase) (J : Phase → Phase →L[ℝ] Phase) (c : ℂ → Phase) {k : ℕ}
    (e : Fin k → ℂ → Phase) : Set HalfMap :=
  {v | ∃ x u, IsDisc L J x u c e ∧ ∀ z : ℍ, v z = u z}

/-- The part `A` of the set of maps `B` contains all maps of `B` near its maps, and a symmetry that
keeps a map of `A` in `B` keeps it in `A`. -/
structure IsOpenPart (S : Subgroup ℝˣ) (A B : Set HalfMap) : Prop where
  subset : A ⊆ B
  eventually_mem : ∀ u ∈ A, ∀ᶠ v in 𝓝[B] u, v ∈ A
  move_mem : ∀ (g : SL(2, ℝ)) (c : ℝˣ), c ∈ S → ∀ u ∈ A, HalfMap.move g c u ∈ B →
    HalfMap.move g c u ∈ A

end KnotContact

end
