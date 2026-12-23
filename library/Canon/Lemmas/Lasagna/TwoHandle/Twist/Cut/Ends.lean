/-
The equation that ends the cut: the born band and the finger with a ball on each side.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Forms
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Triple

/-!
# The ends of the cut

After the cut both the tube and the finger are a strand with one ball beside an annulus or a
sphere with another.  The relators of the annuli and the normalisation of the dots make the two
sides equal, label by label.

## Main definitions

* `Lasagna.TwistModel.IsCutBalls T a Φ b`: the two balls.
* `Lasagna.TwistModel.IsCutDiagram`: the sheets with these balls.
* `Lasagna.TwistModel.CutEnds A T`: the equation.
-/

open scoped Manifold ContDiff
open Metric Set Function

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k k' : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The sheet of `F` and `V` about `a` and straight untwisted strands elsewhere. -/
def cutPieces (a : Strand k) (Φ : ℂ → ℂ) (F : Slice → ℝ) (V : Slice → ℂ × ℂ) :
    Option {c : Strand k // c ≠ a} → Piece m
  | none => ⟨a.1, a.direction, Φ, F, V⟩
  | some c => strandPiece c.1 0

/-- The lane of a side. -/
def sideLane (β : Bool) : ℝ := if β then 0 else -1

/-- Balls about the middle of the tube, one on each side, meeting their lane in flat discs. -/
def IsCutBalls (T : Knot.Tube L) (a : Strand k) (Φ : ℂ → ℂ)
    (b : Bool → Ball (Manifold.Orientation.euclidean 4)) : Prop :=
  ∀ β, (b β).image ⊆ sheetMap T a.1 a.direction Φ '' {p : ℂ × ℂ | 1 < ‖p.1‖ ∧ ‖p.1‖ < 3 / 2 ∧
      3 / 4 < bump p.1 ∧ -2 < p.2.re ∧ p.2.re < 1 ∧
        if β then -(1 / 2) < p.2.re else p.2.re < -(1 / 2)} ∧
    (b β).image ∩ sheetMap T a.1 a.direction Φ ''
        (lift '' {q : Slice | 3 / 4 < bump q.1 ∧ q.2 = sideLane β}) =
      (b β).toFun '' flatDisc

/-- The sheets of `F`, with the fields of the strand and the band, outside the half ball and the
two balls. -/
def IsCutDiagram (T : Knot.Tube L) (a : Strand k) (Φ : ℂ → ℂ) (F : Slice → ℝ) (p q : ℤ)
    (b : Bool → Ball (Manifold.Orientation.euclidean 4))
    (D : Diagram (Sum.elim (fun _ : Bool => roundUnknot) fun _ : Unit => cable T k)
      (cable T k')) : Prop :=
  IsHalfBall (D.ball (.inr ())) ∧ (∀ β, D.ball (.inl β) = b β) ∧
    D.surface.carrier = (⋃ j, (cutPieces a Φ F (cutBaseField Φ p q) j).points T) \
      ⋃ β, (b β).toFun '' Metric.ball 0 1 ∧
    D.surface.frames = {x | x ∈ (⋃ j, (cutPieces a Φ F (cutBaseField Φ p q) j).frames T) ∧
      x.1.proj ∉ ⋃ β, (b β).toFun '' Metric.ball 0 1} ∧
    D.surface.normal = {x | x ∈ (⋃ j, (cutPieces a Φ F (cutBaseField Φ p q) j).normal T) ∧
      x.proj ∉ ⋃ β, (b β).toFun '' Metric.ball 0 1}

/-- **The ends of the cut**: for all labels of the two balls the born band and the finger have
the same value. -/
def CutEnds (A : Theory.{v} R N) (T : Knot.Tube L) : Prop :=
  ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (a : Strand k) (Φ : ℂ → ℂ), IsPairChart a Φ →
    ∀ (p q : ℤ) (b : Bool → Ball (Manifold.Orientation.euclidean 4)), IsCutBalls T a Φ b →
    ∀ (D : Diagram (Sum.elim (fun _ : Bool => roundUnknot) fun _ : Unit => cable T k)
        (cable T (addPair k a.1)))
      (G : Diagram (Sum.elim (fun _ : Bool => roundUnknot) fun _ : Unit => cable T k) (cable T k)),
      IsCutDiagram T a Φ bornFn p q b D → IsCutDiagram T a Φ fingerFn p q b G →
      ∀ (d : Bool ⊕ Unit → ℤ × ℤ)
        (v : ∀ j, A.space (Sum.elim (fun _ : Bool => roundUnknot) (fun _ : Unit => cable T k) j)
          (d j)),
        letI := sumOrder Bool Unit
        cabledValue A D d v = cabledValue A G d v

end Lasagna.TwistModel

end
