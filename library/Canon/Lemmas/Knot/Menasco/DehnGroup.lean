/-
The Dehn group of a diagram code.
-/
import Canon.Diagram.Prime
import Mathlib.GroupTheory.PresentedGroup

/-!
# The Dehn group of a diagram code

Dehn's presentation of the group of a link has a generator for each region of a diagram, standing
for a path that runs from a point above the diagram down through the region to a point below it,
and a relation at each crossing; one region is given the trivial generator.  On a code a corner at
a crossing is given by a dart, the corner `d` lying between the darts `(d.1, d.2 - 1)` and `d`,
and the regions are the cycles of `Diagram.PD.nextCorner`.  At an overcrossing dart `d` the loop
that goes down through the corner `d` and up through the next corner runs once round the
overcrossing strand, and the loop of the opposite dart runs round it the other way.

## Main definitions

* `Knot.DehnGroup D d₀`: the group, with the region of the corner `d₀` trivial;
* `Knot.DehnGroup.of D d₀ d`: the generator of the region of the corner `d`;
* `Knot.DehnGroup.meridian D d₀ d`: the loop round the arc at the dart `d`.
-/

namespace Knot

open Diagram

/-- The relations of Dehn's presentation: corners of one region agree, the corner `d₀` is
trivial, and at each overcrossing dart the two loops round the overcrossing strand cancel. -/
def dehnRels (D : PD) (d₀ : D.Dart) : Set (FreeGroup D.Dart) :=
  Set.range (fun d => FreeGroup.of (D.nextCorner d) * (FreeGroup.of d)⁻¹) ∪ {FreeGroup.of d₀} ∪
    (fun d => FreeGroup.of d * (FreeGroup.of (D.rot d))⁻¹ * FreeGroup.of (D.rot (D.rot d)) *
      (FreeGroup.of (D.rot (D.rot (D.rot d))))⁻¹) '' {d | D.isOver d = true}

/-- The group of Dehn's presentation of a diagram code, based at the region of the corner
`d₀`. -/
abbrev DehnGroup (D : PD) (d₀ : D.Dart) : Type := PresentedGroup (dehnRels D d₀)

namespace DehnGroup

variable (D : PD) (d₀ : D.Dart)

/-- The generator of the region of a corner. -/
def of (d : D.Dart) : DehnGroup D d₀ := PresentedGroup.of d

/-- The loop that goes down through the corner `d` and up through the next corner at the same
crossing: it runs once round the arc at the dart `d`. -/
def meridian (d : D.Dart) : DehnGroup D d₀ := of D d₀ d * (of D d₀ (D.rot d))⁻¹

/-- The generator does not change along a region. -/
theorem of_nextCorner (d : D.Dart) : of D d₀ (D.nextCorner d) = of D d₀ d :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inl (Or.inl ⟨d, rfl⟩))

/-- The generator of the base region is trivial. -/
theorem of_base : of D d₀ d₀ = 1 := PresentedGroup.one_of_mem (Or.inl (Or.inr rfl))

/-- The relation at a crossing. -/
theorem of_crossing {d : D.Dart} (hd : D.isOver d = true) :
    meridian D d₀ d * meridian D d₀ (D.rot (D.rot d)) = 1 := by
  have h := PresentedGroup.one_of_mem (rels := dehnRels D d₀) (Or.inr ⟨d, hd, rfl⟩)
  simpa [meridian, of, PresentedGroup.of, PresentedGroup.mk, mul_assoc] using h

end DehnGroup

end Knot
