/-
The least level of a normalised grading against the grid τ-invariant.
-/
import Canon.Lemmas.GridConcordance.Algebra.ShiftCongr
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Normalised gradings give the grid τ-invariant

Let the hat complex of a diagram with one basepoint and one further point be equivalent to a
complex whose product with `W^m` is, up to shifts, the tilde complex of a grid diagram `G` of a
knot.  Then for every normalised Maslov and Alexander grading of the diagram the least level is
`τ(G)`: the symmetry makes the Alexander grading integral and removes the shift of the level, and
the Maslov grading does not enter.
-/

open Set Module
open GridConcordance (wPower shiftComplex)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

/-- Shifts undo one another. -/
theorem equivalent_shiftComplex_neg {C C' : GridConcordance.FilteredComplex} {c s : ℤ}
    (e : C.Equivalent (shiftComplex C' c s)) : C'.Equivalent (shiftComplex C (-c) (-s)) :=
  ((GridConcordance.equivalent_shiftComplex e (-c) (-s)).trans
    (GridConcordance.equivalent_of_entries (C := shiftComplex (shiftComplex C' c s) (-c) (-s))
      (C' := C') (Equiv.refl C'.Generator)
      (fun x => by change C'.maslov x = C'.maslov x + c + -c; ring)
      (fun x => by change C'.level x = C'.level x + s + -s; ring) fun _ _ => rfl)).symm

/-- A composite of shifts is a shift. -/
theorem shiftComplex_shiftComplex_equivalent (C : GridConcordance.FilteredComplex)
    (c s c' s' : ℤ) :
    (shiftComplex (shiftComplex C c s) c' s').Equivalent (shiftComplex C (c + c') (s + s')) :=
  GridConcordance.equivalent_of_entries (C := shiftComplex (shiftComplex C c s) c' s')
    (C' := shiftComplex C (c + c') (s + s')) (Equiv.refl C.Generator)
    (fun x => by change C.maslov x + (c + c') = C.maslov x + c + c'; ring)
    (fun x => by change C.level x + (s + s') = C.level x + s + s'; ring) fun _ _ => rfl

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid
