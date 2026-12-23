/-
Diagrams of unlinks, with the second basepoints next to the first ones.
-/
import Canon.Lemmas.Links2.LinkFloer.OneInEachComponent
import Canon.Published2.LinkFloer.Diagram

/-!
# Second basepoints next to the first ones

In a pointed diagram put a second basepoint next to every basepoint, so close that no circle passes
between the two.  This gives a diagram of a link, whose components are small circles.

## Main definition

* `Published2.LinkFloer.LinkDiagram.beside`: this diagram.
-/

open Set FloerAnalysis

namespace Published2.LinkFloer

/-- The diagram of a link with the second basepoint `z m` next to the first one `w m`: the two are
different points of a connected set `N m` off all the circles. -/
@[reducible] def LinkDiagram.beside (D : PointedDiagram) (z : Fin D.k → D.Surface)
    (N : Fin D.k → Set D.Surface) (hN : ∀ m, IsPreconnected (N m)) (hw : ∀ m, D.w m ∈ N m)
    (hz : ∀ m, z m ∈ N m) (hl : ∀ m, N m ⊆ (⋃ i, range (D.lower i))ᶜ)
    (hu : ∀ m, N m ⊆ (⋃ i, range (D.upper i))ᶜ) (hne : ∀ m, D.w m ≠ z m) : LinkDiagram where
  toPointedDiagram := D
  z := z
  basepoint_injective := by
    have key : ∀ m, z m ∈ connectedComponentIn (⋃ i, range (D.lower i))ᶜ (D.w m) := fun m =>
      (hN m).subset_connectedComponentIn (hw m) (hl m) (hz m)
    have hmem : ∀ m, D.w m ∈ connectedComponentIn (⋃ i, range (D.lower i))ᶜ (D.w m) := fun m =>
      mem_connectedComponentIn (hl m (hw m))
    have huniq : ∀ m n, D.w n ∈ connectedComponentIn (⋃ i, range (D.lower i))ᶜ (D.w m) → n = m :=
      fun m n h => (D.lower_component (D.w m) (hl m (hw m))).unique h (hmem m)
    refine Function.Injective.sumElim D.w_injective (fun m n h => ?_) fun m n h => ?_
    · refine (huniq m n ?_).symm
      rw [connectedComponentIn_eq (key m), h, ← connectedComponentIn_eq (key n)]
      exact hmem n
    · obtain rfl := huniq n m (h ▸ key n)
      exact hne m h
  lower_component_z p hp := existsUnique_mem_connectedComponentIn (Equiv.refl _)
    (fun m => (hN m).subset_connectedComponentIn (hw m) (hl m) (hz m)) (D.lower_component p hp)
  upper_component_z p hp := existsUnique_mem_connectedComponentIn (Equiv.refl _)
    (fun m => (hN m).subset_connectedComponentIn (hw m) (hu m) (hz m)) (D.upper_component p hp)

end Published2.LinkFloer
