/-
Glued diagrams of a left piece and a right piece, and the idempotents of their generators.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Generators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.SplitQuotient
import Canon.Lemmas.FloerApplications.Based.HatComplex
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.FloerTheory.BorderedMoves.Curves

/-!
# Glued diagrams and the idempotents of their generators

Fix a left piece `L` with a set `eL` of its generators, the chord-free part.  The glued diagram with
a right piece `H` has the pairs of these generators with those of `H` among its generators.

## Main definitions

* `FloerTheory.BorderedUniqueness.gluedBased`: the glued diagram as a based diagram.
* `FloerTheory.BorderedUniqueness.leftIdem`, `rightIdem`: the idempotents of the pieces.
* `FloerTheory.BorderedUniqueness.IsGluedPair`, `hatMatrix`: glued generators and the hat matrix.
* `FloerTheory.BorderedUniqueness.shrinkTo`: a smaller chart at the puncture.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing FarFloer.Based

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1}

/-- The idempotent of a generator of the right piece: the arc left free is the arc of that name. -/
def rightIdem (H : AnalyticBorderedDiagram W) (y : H.Generator) : ZMod 2 :=
  if (1 : Fin 2) ∈ H.occupied y then 0 else 1

/-- The idempotent of a generator of the left piece: the occupied arc is the arc of that name. -/
def leftIdem (L : AnalyticBorderedDiagram W.reverse) (x : L.Generator) : ZMod 2 :=
  if (0 : Fin 2) ∈ L.occupied x then 0 else 1

variable (L : AnalyticBorderedDiagram W.reverse) (H : AnalyticBorderedDiagram W)

/-- The glued diagram, without the count of circles. -/
@[reducible] def gluedBased : BasedDiagram :=
  let D := gluedDiagram L H (by simp only [AnalyticBorderedDiagram.genus]; omega)
  { genus := D.genus
    k := D.k
    d := D.d
    d_pos := D.d_pos
    Surface := D.Surface
    isOfType := D.isOfType
    lower := D.lower
    upper := D.upper
    w := D.w
    lower_isSmoothEmbedding := D.lower_isSmoothEmbedding
    upper_isSmoothEmbedding := D.upper_isSmoothEmbedding
    lower_disjoint := D.lower_disjoint
    upper_disjoint := D.upper_disjoint
    transverse := D.transverse
    w_injective := D.w_injective
    w_notMem := D.w_notMem
    lower_component := D.lower_component
    upper_component := D.upper_component }

/-- The glued generator `z` consists of the points of `x` and of `y`. -/
def IsGluedPair (z : (gluedBased L H).Generator) (x : L.Generator) (y : H.Generator) : Prop :=
  ∀ t, SymmetricProductSpace.mk t = z.1 → range t = left L H '' x.1 ∪ right L H '' y.1

open Classical in
/-- The hat differential as a matrix: at `(z, w)` the coefficient of `w` in the image of `z`. -/
def hatMatrix (D : BasedDiagram)
    (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) :
    Matrix D.Generator D.Generator (ZMod 2) :=
  fun z w => D.hatDifferential J (Finsupp.single z 1) w

/-- The generators of the right piece whose idempotent is that of some chord-free generator of the
left piece: on these the differential of the right piece is read off a split quotient. -/
abbrev MatchedGenerator {A : Type} (eL : A → L.Generator) : Type :=
  {y : H.Generator // ∃ a, leftIdem L (eL a) = rightIdem H y}

/-- The idempotent of such a generator. -/
def matchedIdem {A : Type} {eL : A → L.Generator} (y : MatchedGenerator L H eL) : ZMod 2 :=
  rightIdem H y.1

/-- The chosen generators of the left piece, with their idempotents. -/
def chosenIdem {A : Type} (eL : A → L.Generator) (a : A) : ZMod 2 :=
  leftIdem L (eL a)

/-- The diagram with the chart at the puncture shrunk to the radius `s`. -/
def shrinkTo {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) : AnalyticBorderedDiagram Z :=
  ((BorderedMoves.AlphaCurves.self H).shrink hs.1 hs.2).diagram
    ((BorderedMoves.BetaCurves.self H).shrink hs.2) hs H.transverse

end FloerTheory.BorderedUniqueness

end
