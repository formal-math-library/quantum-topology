/-
Maps of Reidemeister moves in arbitrary position: the interface.
-/
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Lemmas.FloerLinks.MovieDictionary.CyclicThird.Positive
import Canon.Lemmas.FoamCategories.Lasagna.Insertion
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc
import Canon.Lemmas.FoamCategories.Reidemeister.NormalizedMaps

/-!
# Maps of moves in arbitrary position

Two diagrams of segments that agree outside a round disc and differ inside it as the two sides of
a positive Reidemeister move differ can be redrawn, without changing what they are drawn on, so
that there is a map of the move between the new diagrams.

## Main definitions

* `FloerLinks.MovePlacement.Precedes`: the order of the segments on the arcs in a disc.
* `FloerLinks.MovePlacement.IsCleanRim`: segments outside a disc reach it only where arcs go
  on.
* `FloerLinks.MovePlacement.IsStepShape`: the two diagrams are the sides of a positive move.
* `FloerLinks.MovePlacement.HasLocalMaps`: two tangles in a disc have maps of a move whatever
  lies outside.
* `FloerLinks.MovePlacement.HasMoveMaps`: the sides of a move can be redrawn with a map.
-/

noncomputable section

open GlFoam FoamCat
open scoped Manifold ContDiff

namespace FloerLinks.MovePlacement

/-- The segment `e'` is `e` or comes after it on an arc in the disc. -/
def Precedes (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (e e' : Fin D.numEdges) : Prop :=
  Relation.ReflTransGen
    (fun x y => InDisc D U x ∧ InDisc D U y ∧ D.tail y = D.head x) e e'

/-- The segment is the first of an arc in the disc. -/
def IsEntry (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (e : Fin D.numEdges) : Prop :=
  InDisc D U e ∧ ∀ e', D.head e' = D.tail e → ¬InDisc D U e'

/-- The segment is the last of an arc in the disc. -/
def IsExit (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (e : Fin D.numEdges) : Prop :=
  InDisc D U e ∧ ∀ e', D.tail e' = D.head e → ¬InDisc D U e'

/-- An arc in the disc runs from `p` to `q`. -/
def Joins (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (p q : ℝ × ℝ) : Prop :=
  ∃ x y, IsEntry D U x ∧ IsExit D U y ∧ Precedes D U x y ∧ D.tail x = p ∧ D.head y = q

/-- The two segments lie on arcs that enter the disc at one point. -/
def StartsTogether (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (e : Fin D.numEdges)
    (e' : Fin D'.numEdges) : Prop :=
  ∃ x x', IsEntry D U x ∧ IsEntry D' U x' ∧ D.tail x = D'.tail x' ∧ Precedes D U x e ∧
    Precedes D' U x' e'

/-- A segment that is not in the disc meets it at most in an end where a segment in the disc goes
on. -/
def IsCleanRim (D : DrawnDiagram) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ e, ¬InDisc D U e → ∀ x ∈ segment ℝ (D.tail e) (D.head e), x ∈ U →
    (x = D.tail e ∧ ∃ e', InDisc D U e' ∧ D.head e' = x) ∨
      (x = D.head e ∧ ∃ e', InDisc D U e' ∧ D.tail e' = x)

/-- The determinant of the directions of the over and the under segment of a crossing. -/
def crossingDet (D : DrawnDiagram) (c : Fin D.numCrossings) : ℝ :=
  det2 (D.head (D.overEdge c) - D.tail (D.overEdge c))
    (D.head (D.underEdge c) - D.tail (D.underEdge c))

/-- The crossings `x`, `y`, `z` in the disc are those of a top with a middle, a top with a bottom
and a middle with a bottom arc. -/
def IsLayered (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) (x y z : Fin D.numCrossings) : Prop :=
  (m ≤ (x : ℕ) ∧ m ≤ (y : ℕ) ∧ m ≤ (z : ℕ)) ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    SameArc D U (D.overEdge x) (D.overEdge y) ∧ SameArc D U (D.underEdge x) (D.overEdge z) ∧
    SameArc D U (D.underEdge y) (D.underEdge z)

/-- The diagrams differ in the disc as the two sides of a positive Reidemeister move: they have
its numbers of arcs and crossings, each arc keeps its two ends, in a second move one arc is over
at both crossings, and in a third move the three arcs keep their layers, the triangle is
positive and along each arc the crossings come in opposite orders. -/
def IsStepShape (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) : Prop :=
  ∃ a k k', IsMoveKind a k k' ∧ IsMoveShape D U m a k ∧ IsMoveShape D' U m a k' ∧
    (∀ p q, Joins D U p q ↔ Joins D' U p q) ∧
    (a = 2 → (∀ c c' : Fin D.numCrossings, m ≤ (c : ℕ) → m ≤ (c' : ℕ) →
        SameArc D U (D.overEdge c) (D.overEdge c')) ∧
      ∀ c c' : Fin D'.numCrossings, m ≤ (c : ℕ) → m ≤ (c' : ℕ) →
        SameArc D' U (D'.overEdge c) (D'.overEdge c')) ∧
    (a = 3 → ∃ x y z x' y' z', IsLayered D U m x y z ∧ IsLayered D' U m x' y' z' ∧
      StartsTogether D D' U (D.overEdge x) (D'.overEdge x') ∧
      StartsTogether D D' U (D.underEdge x) (D'.underEdge x') ∧
      StartsTogether D D' U (D.underEdge y) (D'.underEdge y') ∧
      CyclicThird.IsPositiveSigns (crossingDet D x) (crossingDet D y) (crossingDet D z) ∧
      (Precedes D U (D.overEdge x) (D.overEdge y) ↔
        Precedes D' U (D'.overEdge y') (D'.overEdge x')) ∧
      (Precedes D U (D.underEdge x) (D.overEdge z) ↔
        Precedes D' U (D'.overEdge z') (D'.underEdge x')) ∧
      (Precedes D U (D.underEdge y) (D.underEdge z) ↔
        Precedes D' U (D'.underEdge z') (D'.underEdge y')))

/-- The tangles of `S` and `S'` in the disc have maps of a move in every pair of diagrams that
agree outside and have these tangles inside. -/
def HasLocalMaps (N : ℕ) (S S' : DrawnDiagram) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ (E E' : DrawnDiagram) (m : ℕ), AgreeOutside E E' U m → SameInside S E U 0 m →
    SameInside S' E' U 0 m → ∃ f : GradedChainMap N E E' 0, IsReidemeisterMap U f

/-- The sides `D` and `D'` of a positive move in a round disc that they touch only at the ends of
their arcs can be redrawn as such diagrams `E` and `E'` with a map of the move in a smaller
concentric disc: a link drawn by `D` under a placement `χ` is drawn by `E` under `χ` after `h`,
the same for the other side, and `h`, `h'` agree off the small disc, which they take onto the
old one. -/
def HasMoveMaps (N : ℕ) : Prop :=
  ∀ (D D' : DrawnDiagram) (c : ℝ × ℝ) (r : ℝ) (m : ℕ), 0 < r →
    AgreeOutside D D' (roundDisc c r) m → CrossingsApart D → CrossingsApart D' →
    IsCleanRim D (roundDisc c r) → TouchesRimAtEnds D (roundDisc c r) →
    TouchesRimAtEnds D' (roundDisc c r) → IsStepShape D D' (roundDisc c r) m →
    ∃ (E E' : DrawnDiagram) (ρ : ℝ) (h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      0 < ρ ∧ (CrossingsApart E ∧ CrossingsApart E') ∧
      (TouchesRimAtEnds E (roundDisc c ρ) ∧ TouchesRimAtEnds E' (roundDisc c ρ)) ∧
      (∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), Draws D L χ → Draws E L (h.trans χ)) ∧
      (∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), Draws D' L χ → Draws E' L (h'.trans χ)) ∧
      Set.EqOn h h' (interior (roundDisc c ρ))ᶜ ∧ h '' roundDisc c ρ = roundDisc c r ∧
      ∃ f : GradedChainMap N E E' 0, IsReidemeisterMap (roundDisc c ρ) f

end FloerLinks.MovePlacement

end
