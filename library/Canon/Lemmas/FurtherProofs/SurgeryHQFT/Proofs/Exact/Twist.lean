/-
The twist of a thickened arc against the vertical and the defect of a framing.
-/
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Exact.TurnNumber
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.Drawing

/-!
# Twists of arcs and defects of framings

A field along a curve that is nowhere parallel to it turns about it by a whole number of turns
against the vertical, if the curve is nowhere vertical and the field starts and ends upright.
For an arc of a braided drawing the field is that of its thickening; for a component of the link
the corresponding number is the framing less the one of the blackboard.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.Exact.normalCoord v F W`: the part of `W` normal to `v` in the frame
  of `F`.
* `FieldTheoryResults.SurgeryHQFT.Exact.IsTwist c W k`: the field `W` makes `k` turns along `c`.
* `FieldTheoryResults.SurgeryHQFT.GraphBraid.HasTwist`: the twist of an arc.
* `FieldTheoryResults.SurgeryHQFT.GraphBraid.framingDefect`: the defect of a framing.
-/

open Set
open scoped InnerProductSpace

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

namespace Exact

/-- The complex coordinate of the part of `W` normal to `v` in the frame whose first vector is
the normal part of `F`, up to positive factors on the two axes. -/
def normalCoord (v F W : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨⟪W, Knot.cross (Knot.cross v F) v⟫_ℝ, ⟪W, Knot.cross v F⟫_ℝ⟩

/-- Over `[0, 1]` the field `W` turns `k` times about the curve `c` against the vertical. -/
def IsTwist (c W : ℝ → EuclideanSpace ℝ (Fin 3)) (k : ℤ) : Prop :=
  IsTurnNumber (fun t => normalCoord (deriv c t) (EuclideanSpace.single 2 1) (W t)) k

end Exact

open CategoryTheory TensorCat DefectTQFT HQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

namespace GraphBraid

/-- The thickening of the arc `a` turns `m` times about its middle line against the vertical. -/
def HasTwist (Q : GraphBraid P) (a : P.graph.Arc) (m : ℤ) : Prop :=
  Exact.IsTwist (fun t => Q.arc a (1 / 2, t, 0))
    (fun t => fderiv ℝ (Q.arc a) (1 / 2, t, 0) (0, 0, 1)) m

/-- The framing of a component of the link less that of the blackboard. -/
def framingDefect (Q : GraphBraid P) (c : Fin Q.components) : ℤ :=
  (Q.tube.corePair c).sphereLinkingNumber 0 1 -
    ReshetikhinTuraev.linkingMatrix Q.word
      (ReshetikhinTuraev.Component.mk Q.word (Q.componentSlot c))
      (ReshetikhinTuraev.Component.mk Q.word (Q.componentSlot c))

theorem isExact_framing {Q : GraphBraid P} (h : ∀ c, Q.framingDefect c = 0) (c) :
    (Q.tube.corePair c).sphereLinkingNumber 0 1 =
      ReshetikhinTuraev.linkingMatrix Q.word
        (ReshetikhinTuraev.Component.mk Q.word (Q.componentSlot c))
        (ReshetikhinTuraev.Component.mk Q.word (Q.componentSlot c)) :=
  sub_eq_zero.1 (h c)

end GraphBraid

end FieldTheoryResults.SurgeryHQFT

end
