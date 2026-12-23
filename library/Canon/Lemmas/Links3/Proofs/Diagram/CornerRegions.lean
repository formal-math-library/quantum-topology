/-
The regions of a link diagram as classes of corners.
-/
import Canon.Lemmas.Knot.Menasco.DehnCover
import Canon.Published3.LinkDiagram.Region

/-!
# The regions of a link diagram as classes of corners

The proof that a meridian of a prime alternating link commutes with few elements of the link group
takes a region of a diagram to be a cycle of corners, `Knot.Menasco.Region`. The official regions
`Published3.LinkDiagram.Region` also contain the two sides of each circle without crossings. So the
former are the official regions that have a corner, and all of them if there is no such circle.

## Main results

* `Published3.Links.CornerRegions.exists_injection`: the regions of the proof among the official
  ones.
* `Published3.Links.CornerRegions.exists_equiv`: the bijection for a diagram without circles
  without crossings.
-/

open Diagram Published3.LinkDiagram

namespace Published3.Links.CornerRegions

variable (D : PD)

/-- The cycles of corners are the official regions that have a corner, and the cycle of a corner is
its region. -/
theorem exists_injection : ∃ f : Knot.Menasco.Region D → Region D,
    Function.Injective f ∧ Set.range f = Set.range (regionAt D) ∧
      ∀ d : D.Dart, f ⟦d⟧ = regionAt D d :=
  ⟨Sum.inl, Sum.inl_injective, (Quotient.mk_surjective.range_comp Sum.inl).symm, fun _ => rfl⟩

/-- In a diagram without circles without crossings every official region is a cycle of corners. -/
theorem exists_equiv (h : D.loops = 0) :
    ∃ e : Knot.Menasco.Region D ≃ Region D, ∀ d : D.Dart, e ⟦d⟧ = regionAt D d := by
  have : IsEmpty (Fin D.loops × Bool) := by
    rw [h]
    infer_instance
  exact ⟨(Equiv.sumEmpty _ _).symm, fun _ => rfl⟩

end Published3.Links.CornerRegions
