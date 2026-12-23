/-
The points of a homotopy colimit over the images of a strict map of diagrams are cofibred.
-/
import Canon.Lemmas.HomotopyCoherent.HocolimCofibred
import Canon.Lemmas.HomotopyCoherent.HocolimMap

/-!
# Cofibred subsets of a homotopy colimit from a strict map

Let `φ` be a strict map from a homotopy coherent diagram `F` to a homotopy coherent diagram `G`.
The images of the maps of `φ` contain the base points and are preserved by the maps of `G`.  So
when each image is cofibred in its space, the points of the homotopy colimit of `G` over these
images form a cofibred subset, under the hypotheses of
`HomotopyCoherentDiagram.Hocolim.cofibred_sub` for `G`.

## Main results

* `HomotopyCoherentDiagram.Hocolim.cofibred_sub_range`: the points over the images of a strict
  map are cofibred.
-/

universe v u w w'

open CategoryTheory unitInterval Set Topology

namespace HomotopyCoherentDiagram

namespace Hocolim

variable {C : Type u} [Category.{v} C] {X : C → Type w} {X' : C → Type w'}
  [∀ c, TopologicalSpace (X c)] [∀ c, TopologicalSpace (X' c)] {pt : ∀ c, X c} {pt' : ∀ c, X' c}
  {F : HomotopyCoherentDiagram X pt} {G : HomotopyCoherentDiagram X' pt'}

/-- **The points over the images of a strict map are cofibred.**  Let `φ` be a strict map of
homotopy coherent diagrams from `F` to `G` such that the image of every map of `φ` is cofibred.
Then the points of the homotopy colimit of `G` over these images form a cofibred subset,
provided that `G` has finitely many sequences of non-identity morphisms and compact spaces,
that its homotopy colimit is a compact Hausdorff space, and that the reduced points of its
pieces are not identified. -/
theorem cofibred_sub_range (φ : StrictMap F G)
    [Finite {s : Σ (x : C) (y : C), Quiver.Path x y // Burnside.NoIdentity s.2.2}]
    [∀ c, CompactSpace (X' c)] [T2Space (Hocolim G).right] [CompactSpace (Hocolim G).right]
    (hU : UniqueReduced G) (h : ∀ c, Cofibred (range (φ.toFun c))) :
    Cofibred (sub G fun c => range (φ.toFun c)) := by
  refine cofibred_sub G hU _ h (fun c => ⟨pt c, φ.map_pt c⟩) ?_
  rintro x y p t _ ⟨b, rfl⟩
  exact ⟨F.map p (t, b), (φ.map_map p t b).symm⟩

end Hocolim

end HomotopyCoherentDiagram
