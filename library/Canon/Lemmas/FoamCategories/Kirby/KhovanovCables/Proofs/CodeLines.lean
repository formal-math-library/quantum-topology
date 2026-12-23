/-
Codes read off cabled diagrams, layer by layer.
-/
import Canon.Bridge.Proofs.BarNatan.CompositeEdges
import Canon.FoamCategories.Kirby.Satellite
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.WordReading

/-!
# Codes on the lines of a cabled diagram

The cable of a framed link is a closed word.  To read it as a given code we name, at every level of
the diagram, the edge or free circle of the code on each parallel of each strand; in a crossing of
two strands the parallels of the one pass those of the other one after the other.

## Main definitions

* `FoamCat.CodeArc`: edges and free circles of a code.
* `FoamCat.IsCornered`: the edges at the corners of a crossing.
* `FoamCat.LayerReads`: the edges on the parallels below and above a layer.
-/

open Canon (LinkDiagram)
open Canon.LinkHomology (MarkedPoint)
open Diagram.Layered

namespace FoamCat

/-- Marked points of a code on the same edge or free circle. -/
abbrev codeSetoid (D : LinkDiagram) : Setoid (MarkedPoint D.toUnorientedDiagram) :=
  ⟨D.SamePlace, Canon.LinkDiagram.samePlace_refl, Canon.LinkDiagram.SamePlace.symm,
    Canon.LinkDiagram.SamePlace.trans⟩

/-- The edges and free circles of a code. -/
abbrev CodeArc (D : LinkDiagram) : Type := Quotient (codeSetoid D)

/-- The edge or free circle of a marked point. -/
abbrev codeArc (D : LinkDiagram) (p : MarkedPoint D.toUnorientedDiagram) : CodeArc D :=
  Quotient.mk _ p

/-- The edges `e` lie at the slots of the crossing `c`, anticlockwise from the lower left corner on,
where the slot `s` is, and the strand from there to the upper right corner passes over if and only
if `o` holds. -/
def IsCornered (D : LinkDiagram) (c : Fin D.numCrossings) (s : Fin 4) (o : Bool)
    (e : Fin 4 → CodeArc D) : Prop :=
  (o = true ↔ s = 1 ∨ s = 3) ∧ ∀ j, e j = codeArc D (.inl (c, s + j))

variable {r : ℕ}

/-- **The arcs of a code beside a layer.**  `bot` and `top` list, strand by strand, the arcs on the
parallels of the strands below and above the layer, each from the left to the right.  In a crossing
the parallel `a` of the strand from the left meets the parallel `b` of the other strand at the
crossing `x a b`; it lies on `ξ a b` before and on `ξ a (b + 1)` after it, the other one on
`η b (a + 1)` before and on `η b a` after it.  The crossing `c` has the slot `slot c` at its lower
left corner. -/
def LayerReads (D : LinkDiagram) (l : TangleLayer r) (bot top : List (List (CodeArc D)))
    (x : ℕ → ℕ → Option (Fin D.numCrossings)) (slot : Fin D.numCrossings → Fin 4) : Prop :=
  ∃ P Q : List (List (CodeArc D)), P.length = l.1.length ∧ Q.length = l.2.2.length ∧
    match l.2.1 with
    | .inl f => f.elim
    | .inr (.inl _) => ∃ X, bot = P ++ [X.reverse, X] ++ Q ∧ top = P ++ Q
    | .inr (.inr (.inl _)) => ∃ X, bot = P ++ Q ∧ top = P ++ [X, X.reverse] ++ Q
    | .inr (.inr (.inr (_, _, o))) => ∃ (A B : ℕ) (ξ η : ℕ → ℕ → CodeArc D),
        bot = P ++ [(List.range A).map (ξ · 0), (List.range B).map (η · A)] ++ Q ∧
        top = P ++ [(List.range B).map (η · 0), (List.range A).map (ξ · B)] ++ Q ∧
        ∀ a < A, ∀ b < B, ∃ c, x a b = some c ∧
          IsCornered D c (slot c) o ![ξ a b, η b (a + 1), ξ a (b + 1), η b a]

end FoamCat
