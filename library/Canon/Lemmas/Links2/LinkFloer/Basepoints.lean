/-
The basepoints of a Heegaard diagram of a link.
-/
import Canon.Lemmas.Links2.LinkFloer.OneInEachComponent
import Canon.Published2.LinkFloer.Diagram

/-!
# The basepoints of a diagram of a link

## Main results

* `Published2.LinkFloer.LinkDiagram.z_notMem`, `LinkDiagram.z_injective`, `LinkDiagram.w_ne_z`: the
  basepoints of a diagram of a link lie off the circles and are different points.
-/

open Set

namespace Published2.LinkFloer

namespace LinkDiagram

variable (D : LinkDiagram)

/-- The basepoints of the second kind lie off all the circles. -/
theorem z_notMem (m : Fin D.k) :
    D.z m ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j) := fun h => h.elim
  (fun h => mem_of_existsUnique (F := (⋃ i, range (D.lower i))ᶜ)
    (fun i h => D.w_notMem i (Or.inl h)) D.lower_component D.lower_component_z m h)
  fun h => mem_of_existsUnique (F := (⋃ j, range (D.upper j))ᶜ)
    (fun i h => D.w_notMem i (Or.inr h)) D.upper_component D.upper_component_z m h

/-- The basepoints of the second kind are distinct. -/
theorem z_injective : Function.Injective D.z := fun _ _ h =>
  Sum.inr_injective (D.basepoint_injective h)

/-- No point is a basepoint of both kinds. -/
theorem w_ne_z (m n : Fin D.k) : D.w m ≠ D.z n := fun h =>
  Sum.inl_ne_inr (D.basepoint_injective (a₁ := .inl m) (a₂ := .inr n) h)

end LinkDiagram

end Published2.LinkFloer
