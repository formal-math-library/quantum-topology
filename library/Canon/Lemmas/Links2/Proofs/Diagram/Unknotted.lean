import Canon.Bridge.Proofs.Diagram.Unknotted
import Canon.Lemmas.Links2.Proofs.Diagram.UnorientedCode

/-!
# Unknotted diagrams

`Canon.UnorientedDiagram.IsUnknotted` asks that a smooth knot drawn by a code be smoothly isotopic
to the trivial knot; `Diagram.PD.IsUnknotted` compares polygonal knots by continuous ambient
isotopies. The two conditions agree for every code.

## Main result

* `Published2.Links.Diagram.isUnknotted_iff`: an unoriented code is unknotted exactly when it is
  planar and the labelled code read from it is unknotted.
-/

namespace Published2.Links.Diagram

open _root_.Diagram PD

/-- A planar unoriented code is unknotted exactly when the labelled code read from it is. -/
theorem isUnknotted_ofUnoriented_iff {D : Canon.UnorientedDiagram} (h : D.IsPlanar) :
    (ofUnoriented D h).IsUnknotted ↔ D.IsUnknotted := by
  rw [isUnknotted_iff_toUnoriented, toUnoriented_ofUnoriented]

/-- For every unoriented code, planar or not: some knot that it draws is isotopic to the trivial
knot exactly when the code is planar and the labelled code read from it is unknotted. -/
theorem isUnknotted_iff (D : Canon.UnorientedDiagram) :
    D.IsUnknotted ↔ ∃ h : D.IsPlanar, (ofUnoriented D h).IsUnknotted := by
  refine ⟨fun hD => ?_, fun ⟨h, hD⟩ => (isUnknotted_ofUnoriented_iff h).1 hD⟩
  obtain ⟨-, L, hL, -⟩ := id hD
  exact ⟨hL.isPlanar, (isUnknotted_ofUnoriented_iff hL.isPlanar).2 hD⟩

end Published2.Links.Diagram
