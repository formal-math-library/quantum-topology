/-
Product cobordisms of a cable whose fields turn, and their action on the cabled homology.
-/
import Canon.Lemmas.Lasagna.TwoHandle.ValueClass
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Steps

/-!
# Turned products

The product of a cable with the shell may carry fields that turn a whole number of times along
each strand as the radius grows.  In the cabled homology these cobordisms are to act as the
identity.

## Main definitions

* `Lasagna.TwistModel.turnField T a n ρ t`: the field that turns `n` times.
* `Lasagna.TwistModel.IsTwisted T n E`: `E` is the product whose strand `a` turns `n a` times.
* `Lasagna.TwistModel.TwistInvariant A T`: these products act as the identity.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna.TwistModel

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The share of the turns that is made by the radius `ρ`: none up to `5/8`, all from `7/8` on. -/
def turnProfile (ρ : ℝ) : ℝ := rise (5 / 8) (1 / 4) ρ

theorem turnProfile_eq_zero {ρ : ℝ} (h : ρ ≤ 5 / 8) : turnProfile ρ = 0 :=
  rise_eq_zero (by norm_num) h

theorem turnProfile_eq_one {ρ : ℝ} (h : 7 / 8 ≤ ρ) : turnProfile ρ = 1 :=
  rise_eq_one (by norm_num) (by linarith)

theorem contDiff_turnProfile : ContDiff ℝ ∞ turnProfile := contDiff_rise

/-- The vector of the disc that has made the share `turnProfile ρ` of `n` turns, from `I`. -/
def turnVec (n : ℤ) (ρ : ℝ) : ℂ :=
  Complex.I * Complex.exp ((2 * Real.pi * n * turnProfile ρ : ℝ) * Complex.I)

/-- The field of the strand `a` at the radius `ρ` when it turns `n` times. -/
def turnField (T : Knot.Tube L) {k : (Fin m → ℕ) × (Fin m → ℕ)} (a : Strand k) (n : ℤ) (ρ t : ℝ) :
    TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) :=
  radialField ρ (T.parallelField a.point (turnVec n ρ) a.1 t)

/-- The diagram `E` is the product of the cable with the shell, the field of the strand `a`
turning `n a` times. -/
def IsTwisted (T : Knot.Tube L) {k : (Fin m → ℕ) × (Fin m → ℕ)} (n : Strand k → ℤ)
    (E : Diagram (fun _ : Unit => cable T k) (cable T k)) : Prop :=
  IsHalfBall (E.ball ()) ∧
    E.surface.carrier = strandCylinders T (fun (a : Strand k) _ => a.point) ∧
    E.surface.normal = {x | ∃ (a : Strand k) (t : ℝ), ∃ ρ ∈ Icc (1 / 2 : ℝ) 1,
      x = turnField T a (n a) ρ t}

/-- The turned products act as the identity on the cabled homology. -/
def TwistInvariant (A : Theory.{v} R N) (T : Knot.Tube L) : Prop :=
  ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (n : Strand k → ℤ)
    (E : Diagram (fun _ : Unit => cable T k) (cable T k)), IsTwisted T n E →
    ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
      cabledValue A E (fun _ => d) (fun _ => v) =
        cableClass A T k (DirectSum.of (fun p => A.space (cable T k) p) d v)

end Lasagna.TwistModel

end
