/-
Every knot group has a presentation with one relator less than generators.
-/
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Knot.SeifertInvariance

/-!
# Every knot group has a presentation of deficiency one

The fundamental group of the complement of a knot in the 3-sphere has a presentation with one
relator less than generators (`Knot.Link.exists_deficiency_one_presentation`).

The knot is isotopic to the image of a knot of `ℝ³` with regular vertical projection.  Such a knot
is cut into monotone arcs, each passing over or under all the arcs that it crosses, and a
homeomorphism of space carries it onto a bridge system, whose complement has such a presentation
by the theorem of Seifert and van Kampen.  Homeomorphisms of the ambient space carry complements
onto complements, and removing the point at infinity does not change the group.
-/

open scoped Manifold
open Set Metric

namespace FurtherProofs.RationalSurgery.Knot

open _root_.Knot

section Compl

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism that carries a set onto another induces an isomorphism of the fundamental
groups of the complements, at corresponding base points. -/
theorem nonempty_mulEquiv_fundamentalGroup_compl_image (f : X ≃ₜ Y) {A : Set X} {B : Set Y}
    (h : B = f '' A) (x : ↥Aᶜ) :
    Nonempty (FundamentalGroup ↥Aᶜ x ≃* FundamentalGroup ↥Bᶜ (complHomeomorph f h x)) :=
  ⟨FundamentalGroup.mulEquivOfHomotopyEquiv (complHomeomorph f h).toHomotopyEquiv x⟩

end Compl

end FurtherProofs.RationalSurgery.Knot
