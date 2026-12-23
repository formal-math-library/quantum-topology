/-
A plaquette system as a family of plaquette curves.
-/
import Canon.LatticeConjectures.PlaquetteCurves

/-!
# Plaquette systems as plaquette curves

## Main definitions

* `LatticeConjectures.ofSystem`: a plaquette system seen as plaquette curves.
-/

namespace LatticeConjectures

open CombinatorialMapB

variable {D V E F : Type*} [Finite D] [DecidableEq D] {Γ : CombinatorialMapB D V E F} {P : Type*}

/-- A plaquette system as a family of plaquette curves: each curve happens to pass an edge at
most once. -/
def ofSystem (S : Γ.PlaquetteSystem P) : PlaquetteCurves Γ P where
  trivalent := S.trivalent
  mid := S.mid
  corner := S.corner
  chord := S.chord
  start := S.start
  chord_chord := S.chord_chord
  chord_ne := S.chord_ne
  chord_vert := S.chord_vert
  chord_sheet := S.chord_sheet
  noncrossing := S.noncrossing
  start_mid := S.start_mid
  cover := S.cover

end LatticeConjectures
