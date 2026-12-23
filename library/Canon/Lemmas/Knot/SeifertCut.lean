/-
The complement of a surface inside the complement of its boundary curve.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Basic

/-!
# A surface of `ℝ³` inside the complement of its boundary curve

Let `F` be a surface in `ℝ³` with boundary curve `C`.  The complement of `C` is cut by `F` into
the open set `Knot.cutOpen F C` of the points off the surface; what is left of the surface, the
set `F \ C`, maps to `F` by the inclusion `Knot.inclDiff F C`.  These are the pieces in which the
complement of a knot is described from a Seifert surface.

* `Knot.cutOpen F C`: the points of the complement of `C` that do not lie on `F`.
* `Knot.inclDiff F C`: the inclusion of `F \ C` in `F`.
-/

namespace Knot

variable (F C : Set (EuclideanSpace ℝ (Fin 3)))

/-- The complement of the surface `F` inside the complement of its boundary curve `C`: the points
of `ℝ³` off `C` that do not lie on `F`. -/
def cutOpen : Set ↥(Cᶜ) :=
  {x | (x : EuclideanSpace ℝ (Fin 3)) ∉ F}

variable {F C}

/-- A point off the curve `C` lies in `Knot.cutOpen F C` exactly when it does not lie on `F`. -/
@[simp] theorem mem_cutOpen {x : ↥(Cᶜ)} : x ∈ cutOpen F C ↔ (x : EuclideanSpace ℝ (Fin 3)) ∉ F :=
  Iff.rfl

/-- The complement of a closed surface `F` in the complement of `C` is open. -/
theorem isOpen_cutOpen (hF : IsClosed F) : IsOpen (cutOpen F C) :=
  hF.isOpen_compl.preimage continuous_subtype_val

variable (F C)

/-- The inclusion of the surface without its boundary curve in the surface. -/
def inclDiff : C(↥(F \ C), ↥F) :=
  ⟨Set.inclusion Set.sdiff_subset, continuous_inclusion _⟩

variable {F C}

/-- The inclusion of `F \ C` in `F` does not move the points. -/
@[simp] theorem coe_inclDiff (p : ↥(F \ C)) :
    (inclDiff F C p : EuclideanSpace ℝ (Fin 3)) = p :=
  rfl

end Knot
