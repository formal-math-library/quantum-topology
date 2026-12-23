/-
The two isotopies before the cut.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Ends
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Laws

/-!
# The sheets before the cut

The tube form with matching turns has the value of the born band with the tube put in, and the
finger with the tube put in is a turned product.

## Main definitions

* `Lasagna.TwistModel.bornTube`, `Lasagna.TwistModel.fingerTube`: the sheets with the tube.
* `Lasagna.TwistModel.TubeStep A T`, `Lasagna.TwistModel.FingerStep A T`: the two equations.
-/

open Set Function
open scoped Manifold

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The born band and the strand joined by the tube. -/
def bornTube : Slice → ℝ := sheetOver bornFn tubeProfile 1

/-- The finger: the sphere and the strand joined by the tube. -/
def fingerTube : Slice → ℝ := sheetOver fingerFn tubeProfile 1

/-- The tube form with matching turns has the value of the born band with the tube. -/
def TubeStep (A : Theory.{v} R N) (T : Knot.Tube L) : Prop :=
  ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (a : Strand k) (Φ : ℂ → ℂ), IsPairChart a Φ → ∀ ε : ℝ,
    ε = 1 ∨ ε = -1 → ∃ κ : ℤ, ∀ p q r : ℤ, ∃ θ : Bool → ℝ, HasSideAngles θ (cutVec Φ ε) ∧
      ∀ D D' : Diagram (fun _ : Unit => cable T k) (cable T (addPair k a.1)),
        IsTurnedTriple T a Φ tubeForm p q r (r - κ) D →
        IsPieces T (cutPieces a Φ bornTube (cutField Φ ε θ p q)) D' →
        ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
          cabledValue A D (fun _ => d) (fun _ => v) = cabledValue A D' (fun _ => d) (fun _ => v)

/-- The finger is the product whose strand turns by the difference of its turns. -/
def FingerStep (A : Theory.{v} R N) (T : Knot.Tube L) : Prop :=
  ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (a : Strand k) (Φ : ℂ → ℂ), IsPairChart a Φ →
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ (ε : ℝ), ε = 1 ∨ ε = -1 → ∀ θ : Bool → ℝ,
      HasSideAngles θ (cutVec Φ ε) → ∀ p q : ℤ,
      ∀ G E : Diagram (fun _ : Unit => cable T k) (cable T k),
        IsPieces T (cutPieces a Φ fingerTube (cutField Φ ε θ p q)) G →
        IsTwisted T (Pi.single a (σ * (p - q))) E →
        ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
          cabledValue A G (fun _ => d) (fun _ => v) = cabledValue A E (fun _ => d) (fun _ => v)

end Lasagna.TwistModel

end
