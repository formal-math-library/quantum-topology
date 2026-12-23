/-
The standard diagrams of small knots and links: official version and codes of the examples.
-/
import Canon.Diagram.Reidemeister
import Canon.Diagram.Witnesses.Standard
import Canon.Published2.StandardDiagram

/-!
# Standard diagrams of small knots and links

The examples `Diagram.Example.*` list the arcs of each diagram, the official diagrams
`Published2.StandardDiagram.*` are closures of braids. They differ by a relabelling of the
crossings and of the four ends at each crossing.

## Main results

* `Published2.Links.StandardDiagram.unlink_eq`, `empty_eq`, `unknot_eq`: the trivial links.
* `Published2.Links.StandardDiagram.hopf_isoCarrying`: the Hopf link with its orientation.
* `Published2.Links.StandardDiagram.trefoilLeft_isoCarrying`: the left-handed trefoil.
* `Published2.Links.StandardDiagram.whitehead_iso`: the Whitehead link.
* `Published2.Links.StandardDiagram.knot819_iso`: the knot `8_19`.
-/

namespace Published2.Links.StandardDiagram

open Diagram

/-- The two diagrams of the unlink with `k` components are equal. -/
theorem unlink_eq (k : ℕ) : Example.unlink k = Published2.StandardDiagram.unlink k := by
  unfold Example.unlink Published2.StandardDiagram.unlink
  congr 1 <;> exact funext fun d => d.1.elim0

/-- The two empty diagrams are equal. -/
theorem empty_eq : Example.empty = Published2.StandardDiagram.empty :=
  unlink_eq 0

/-- The two diagrams of the unknot without crossings are equal. -/
theorem unknot_eq : Example.unknot = Published2.StandardDiagram.unknot :=
  unlink_eq 1

/-- The two diagrams of the positive Hopf link with their orientations differ by a relabelling. -/
theorem hopf_isoCarrying :
    PD.IsoCarrying Example.hopf Published2.StandardDiagram.hopf Example.hopfOrientation.out
      Published2.StandardDiagram.hopfOrientation.out := by
  decide

/-- The two diagrams of the Hopf link differ by a relabelling. -/
theorem hopf_iso : Example.hopf.Iso Published2.StandardDiagram.hopf := by
  decide

/-- The two diagrams of the left-handed trefoil with their orientations differ by a relabelling. -/
theorem trefoilLeft_isoCarrying :
    PD.IsoCarrying Example.trefoilLeft Published2.StandardDiagram.trefoilLeft
      Example.trefoilLeftOrientation.out Published2.StandardDiagram.trefoilLeftOrientation.out := by
  decide

/-- The two diagrams of the left-handed trefoil differ by a relabelling. -/
theorem trefoilLeft_iso : Example.trefoilLeft.Iso Published2.StandardDiagram.trefoilLeft := by
  decide

/-- The two diagrams of the Whitehead link differ by a relabelling. -/
theorem whitehead_iso : Example.whitehead.Iso Published2.StandardDiagram.whitehead :=
  ⟨by decide, (Equiv.swap 3 4 : Equiv.Perm (Fin 5)), ![2, 1, 0, 3, 1], by decide, by decide⟩

/-- The relabelling of the crossings of the diagram of `8_19`. -/
def knot819Equiv : Fin 8 ≃ Fin 8 where
  toFun := ![7, 3, 2, 6, 5, 0, 1, 4]
  invFun := ![5, 6, 2, 1, 7, 4, 3, 0]
  left_inv := by decide
  right_inv := by decide

/-- The two diagrams of the knot `8_19` differ by a relabelling. -/
theorem knot819_iso : Example.knot819.Iso Published2.StandardDiagram.knot819 :=
  ⟨by decide, knot819Equiv, fun _ => 0, by decide, by decide⟩

end Published2.Links.StandardDiagram
