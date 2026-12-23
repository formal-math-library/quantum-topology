/-
Tangent fields with the points of a moving tuple as their poles.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Index.EulerField
import Canon.Lemmas.FurtherNotions.TriangleChern.ChernPairing

/-!
# Tangent fields of a moving tuple

Let the points `q t k` of a Riemann surface move along the circles of the first family of a Heegaard
triple, as the points of the first edge of a triangle do.  A field of the tuple is a tangent field
`Y t` without zeros off these points and the basepoint, with the index `-2` at each of them, that
turns once along each of the circles pushed to the left.

## Main definitions

* `FloerAnalysis.TriangleSpinClass.IsTupleField V Φ a z q Y`: the fields `Y t`.
-/

open Set Filter HeegaardFloer PoleDegree
open FloerAnalysis.IND FloerAnalysis.TransverseField
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The integer `n` is the number of turns of the field `V` against the field `Y` along the closed
curve `γ`, moved a little by `Φ`. -/
def IsPushedTurn (V : S → ℂ) (Φ : ℝ → S → S) (Y : S → ℂ) (γ : Circle → S) (n : ℤ) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] 0,
    Winds (fun θ => V (Φ r (γ (Circle.exp θ))) / Y (Φ r (γ (Circle.exp θ)))) n

/-- The tangent fields `Y t`, for the times `t` from `0` to `1`, are *fields of the tuple* `q t` of
points that move along the circles `a`: they are continuous and without zeros off these points and
the point `z`, they have the index `-2` at the points of the tuple, and the field `V` turns `-1`
times against them along the circles `a`, pushed along `V` by `Φ`. -/
structure IsTupleField (V : S → ℂ) (Φ : ℝ → S → S) (a : Fin d → Circle → S) (z : S)
    (q : ℝ → Fin d → S) (Y : ℝ → S → ℂ) : Prop where
  /-- The fields are continuous, also in the time. -/
  continuousOn : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
    ContinuousOn (fun x : ℝ × S => component (Y x.1) φ x.2)
      {x | x.1 ∈ Icc 0 1 ∧ x.2 ∈ φ.source ∧ x.2 ∉ insert z (range (q x.1))}
  /-- They have no zeros. -/
  ne_zero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∉ insert z (range (q t)), Y t p ≠ 0
  /-- The index at the points of the tuple is `-2`. -/
  winds : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ∀ᶠ r : ℝ in 𝓝[>] 0,
    Winds (fun θ => component (Y t) (chartAt ℂ (q t k))
      ((chartAt ℂ (q t k)).symm (chartAt ℂ (q t k) (q t k) + r * rim θ))) (-2)
  /-- The turns along the circles. -/
  isPushedTurn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, IsPushedTurn V Φ (Y t) (a k) (-1)

end FloerAnalysis.TriangleSpinClass

end
