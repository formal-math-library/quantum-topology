/-
Relabellings and the class of the all-x oriented resolution.
-/
import Canon.Lemmas.Khovanov.Transverse.MoveImages

/-!
# Relabellings and the class of the oriented resolution

A relabelling keeps the height and the degree of enhanced states, so it keeps the number of
Seifert circles of diagrams whose directions correspond.

## Main results

* `KhovanovB.numCircles_seifertResolution_of_isIsoVia`: the Seifert circles are as many.
* `KhovanovB.EnhancedState.height_qDegree_isoEquiv`: the bidegree is kept.
-/

namespace KhovanovB

open Diagram

universe u

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- A relabelling keeps the height and the degree of an enhanced state. -/
theorem EnhancedState.height_qDegree_isoEquiv (h : D.IsIsoVia D' e r) (x : EnhancedState D) :
    (EnhancedState.isoEquiv h x).height = x.height ∧
      (EnhancedState.isoEquiv h x).qDegree = x.qDegree := by
  constructor
  · rw [height_eq_cube, height_eq_cube, ← PlanarCube.height_isoEquiv h]
    simp [EnhancedState.isoEquiv]
  · rw [qDegree_eq_cube, qDegree_eq_cube, ← PlanarCube.qDegree_isoEquiv h]
    simp [EnhancedState.isoEquiv]

/-- Relabelled diagrams with corresponding directions have equally many Seifert circles. -/
theorem numCircles_seifertResolution_of_isIsoVia (h : D.IsIsoVia D' e r) (o : D.Orientation)
    (o' : D'.Orientation) (ho : ∀ d, o'.out d = (h.mapOrientation o).out d) :
    D'.numCircles (D'.seifertResolution o') = D.numCircles (D.seifertResolution o) := by
  obtain ⟨hh, hq⟩ := EnhancedState.height_qDegree_isoEquiv h
    ⟨D.seifertResolution o, fun _ => true⟩
  rw [isoEquiv_allX_seifertResolution h o o' ho] at hh hq
  rw [qDegree_allX_seifertResolution, qDegree_allX_seifertResolution] at hq
  rw [height_allX_seifertResolution, height_allX_seifertResolution] at hh
  omega

end KhovanovB
