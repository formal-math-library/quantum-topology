/-
Simple folds of families of functions, and the lines near a chord at which two chords are born.
-/
import Canon.KnotContact.LinkChord
import Canon.Lemmas.KnotContact.MorseChords
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Target
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.LineFamily

/-!
# Folds

At a simple fold of a family of functions two critical points are born or die.  The chords of a link
between two of its sheets are the critical points of the difference of their support functions, so
near a degenerate chord of a generic family the lines of the flow have the coordinates of
`LineFamily.IsFold`, which depend smoothly on half the distance `a` of the two chords.

## Main definitions

* `KnotContact.IsFoldPoint f t x`: simple folds.
* `KnotContact.IsSheet L t₀ x₀ ρ q`: sheets of a family of cones, given by the directions.
* `KnotContact.LinkChord.IsNondegenerate`: one nondegenerate chord.
* `KnotContact.IsFoldFamily`: the lines near a degenerate chord of a family.
-/

open Set Metric
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

open Compactness (relDist)

/-- At the time `t` the point `x` is a degenerate critical point of the functions `f t`, and a simple
fold: the second derivative vanishes on the multiples of one vector only, and along it the third
derivative and the change of the first derivative with the time are not zero. -/
def IsFoldPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E → ℝ) (t : ℝ)
    (x : E) : Prop :=
  fderiv ℝ (f t) x = 0 ∧ ∃ v : E,
    (∀ w, fderiv ℝ (fderiv ℝ (f t)) x w = 0 ↔ ∃ c : ℝ, w = c • v) ∧
      iteratedDeriv 3 (fun c : ℝ => f t (x + c • v)) 0 ≠ 0 ∧
      deriv (fun s => fderiv ℝ (f s) x v) t ≠ 0

/-- Near the point `x₀` and the time `t₀` the cones `L t` consist of the points `(q (t, p), p)`. -/
structure IsSheet (L : ℝ → Set Phase) (t₀ : ℝ) (x₀ : Phase) (ρ : ℝ) (q : ℝ × Space → Space) :
    Prop where
  pos : 0 < ρ
  contDiffOn : ContDiffOn ℝ ∞ q (ball t₀ ρ ×ˢ ball x₀.2 ρ)
  apply_eq : q (t₀, x₀.2) = x₀.1
  inner_fderiv : ∀ t ∈ ball t₀ ρ, ∀ p ∈ ball x₀.2 ρ, ∀ v,
    ⟪p, fderiv ℝ (fun p => q (t, p)) p v⟫ = 0
  mem_iff : ∀ t ∈ ball t₀ ρ, ∀ x ∈ ball x₀ ρ, x ∈ L t ↔ x.1 = q (t, x.2)

/-- The unit vectors near `e 0`, for an orthonormal triple `e`. -/
def unitChart (e : Fin 3 → Space) (u : ℝ × ℝ) : Space :=
  ‖e 0 + u.1 • e 1 + u.2 • e 2‖⁻¹ • (e 0 + u.1 • e 1 + u.2 • e 2)

/-- The chord is a nondegenerate critical point of the distance. -/
def LinkChord.IsNondegenerate {K : SpaceKnot} {p : Space} (c : LinkChord K p) : Prop :=
  (∀ h : c.IsPure, (c.toReebChord h).hessian.det ≠ 0) ∧
    (c.IsToKnot → footHessian K p c.finish.1 ≠ 0) ∧ (c.IsFromKnot → footHessian K p c.start.1 ≠ 0)

theorem HasMorseLinkChords.isNondegenerate {K : SpaceKnot} {p : Space}
    (h : HasMorseLinkChords K p) (c : LinkChord K p) : c.IsNondegenerate := by
  have key : c.finish.1 - c.start.1 = c.length • c.start.2 := add_sub_cancel_left _ _
  refine ⟨fun hc => h.pure _, ?_, ?_⟩
  · rintro ⟨h1, s, h2, -, h3⟩
    have h4 : c.finish.1 - p = _ := (congrArg (c.finish.1 - ·) h1.1.symm).trans key
    rw [← h2]
    refine h.mixed s ?_
    rw [h2, h4, real_inner_smul_left]
    exact mul_eq_zero_of_right _ h3
  · rintro ⟨⟨s, h2, -, h3⟩, h1⟩
    have h4 : p - c.start.1 = _ := (congrArg (· - c.start.1) h1.1.symm).trans key
    rw [← h2]
    refine h.mixed s ?_
    rw [h2, ← neg_sub, h4, inner_neg_left, real_inner_smul_left, h3, mul_zero, neg_zero]

/-- Coordinates near a chord of length `b` that begins at the point `x` of the cone `L t₀`, for the
cones `L (τ a)`.  They depend smoothly on `a`, contain all points within `δ` of the chord, and for
`a > 0` the two chords are there.  On the other side of the time `t₀` there are no chords near. -/
structure IsFoldFamily (L : ℝ → Set Phase) (t₀ : ℝ) (x : Phase) (b : ℝ) (G : ℝ → LineFamily)
    (τ : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (σ r ϱ ε δ : ℝ) : Prop where
  pos : 0 < δ
  abs_eq_one : |σ| = 1
  time_zero : τ 0 = t₀
  continuousOn_time : ContinuousOn τ (Icc 0 δ)
  strictMonoOn_time : StrictMonoOn (fun a => σ * τ a) (Icc 0 δ)
  contDiffOn : ContDiffOn ℝ ∞ (fun y : ℝ × ℂ × ℂ => ((G y.1).base y.2, (G y.1).direction y.2))
    (Ioo (-δ) (2 * δ) ×ˢ ball 0 (2 * r))
  isContact : ∀ a ∈ Icc 0 δ, (G a).IsContact (2 * r) b
  isFold : ∀ a ∈ Icc 0 δ, (G a).IsFold (L (τ a)) r b ϱ a ε (h a)
  point_zero : (G 0).point 0 0 1 = x
  mem_region : ∀ a ∈ Icc 0 δ, ∀ z ∈ Icc 0 b, ∀ y, relDist y ((G 0).point 0 z 1) ≤ δ →
    y ∈ (G a).region r b
  notMem : ∀ t, 0 < σ * (t₀ - t) → σ * (t₀ - t) < δ → ∀ y ∈ L t, ‖y.2‖ = 1 → relDist y x ≤ δ →
    ∀ T, |T - b| ≤ δ → reebFlow T y ∉ L t

end KnotContact

end
