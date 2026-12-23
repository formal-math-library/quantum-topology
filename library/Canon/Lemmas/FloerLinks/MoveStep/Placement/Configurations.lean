/-
Arcs across a round disc with transversal straight crossings.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Twist
import Canon.LinkPoly.FoamEvaluation.Diagram

/-!
# Arcs across a round disc

Finitely many parametrised arcs run across a round disc and meet one another and themselves in
given pairs of parameters, near which they are straight and cross.

## Main definitions

* `FloerLinks.MovePlacement.IsArcs`: such a system of arcs.
* `FloerLinks.MovePlacement.IsLeftTurn`: at a pair of parameters the second branch crosses the
  first from right to left.
* `FloerLinks.MovePlacement.CarriesArcs`: a map of the plane carries one system onto another.
* `FloerLinks.MovePlacement.HaveSameOrder`: two families of points on two circles are in the
  same cyclic order.
-/

noncomputable section

open Set GlFoam

namespace FloerLinks.MovePlacement

variable {a : ℕ}

/-- The first branch is straight near `p.1` and the second near `p.2`, with velocities `v`
and `w`. -/
def IsStraightAt (γ : Fin a → ℝ → ℝ × ℝ) (p : (Fin a × ℝ) × Fin a × ℝ) (v w : ℝ × ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∀ u : ℝ, |u| ≤ δ →
    γ p.1.1 (p.1.2 + u) = γ p.1.1 p.1.2 + u • v ∧ γ p.2.1 (p.2.2 + u) = γ p.2.1 p.2.2 + u • w

/-- The second branch at the pair of parameters crosses the first from its right to its left. -/
def IsLeftTurn (γ : Fin a → ℝ → ℝ × ℝ) (p : (Fin a × ℝ) × Fin a × ℝ) : Prop :=
  ∃ v w, IsStraightAt γ p v w ∧ 0 < det2 v w

/-- The arcs `γ i` on `[0, 1]` run across the disc of radius `r` about `c` from the circle to the
circle, and their multiple points are the pairs of `P`, where they cross straight. -/
structure IsArcs (c : ℝ × ℝ) (r : ℝ) (γ : Fin a → ℝ → ℝ × ℝ)
    (P : Set ((Fin a × ℝ) × Fin a × ℝ)) : Prop where
  pos : 0 < r
  continuousOn : ∀ i, ContinuousOn (γ i) (Icc 0 1)
  norm_ends : ∀ i, ‖planeVector c (γ i 0)‖ = r ∧ ‖planeVector c (γ i 1)‖ = r
  norm_lt : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, ‖planeVector c (γ i u)‖ < r
  meet : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ i s = γ j t → (i, s) ≠ (j, t) →
    ((i, s), j, t) ∈ P ∨ ((j, t), i, s) ∈ P
  mem : ∀ p ∈ P, p.1.2 ∈ Ioo (0 : ℝ) 1 ∧ p.2.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ≠ p.2 ∧
    γ p.1.1 p.1.2 = γ p.2.1 p.2.2
  cross : ∀ p ∈ P, ∃ v w, IsStraightAt γ p v w ∧ det2 v w ≠ 0

/-- The map carries each arc of the first system onto that of the second with its direction. -/
def CarriesArcs (k : ℝ × ℝ → ℝ × ℝ) (γ γ' : Fin a → ℝ → ℝ × ℝ) : Prop :=
  ∀ i, ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc 0 1) ∧ StrictMonoOn σ (Icc 0 1) ∧ σ 0 = 0 ∧ σ 1 = 1 ∧
    ∀ u ∈ Icc (0 : ℝ) 1, k (γ i u) = γ' i (σ u)

/-- An end of an arc: the first for `false`, the last for `true`. -/
def arcEnd (γ : Fin a → ℝ → ℝ × ℝ) (x : Fin a × Bool) : ℝ × ℝ :=
  γ x.1 (if x.2 then 1 else 0)

/-- The points `p` on the circle of radius `r` about `c` and `p'` on that of radius `r'` about
`c'` are in the same cyclic order. -/
def HaveSameOrder {ι : Type*} (c c' : ℝ × ℝ) (r r' : ℝ) (p p' : ι → ℝ × ℝ) : Prop :=
  ∃ (n : ℕ) (f : Fin n → ι) (θ θ' : ℕ → ℝ), Function.Bijective f ∧ IsKnots n θ ∧ IsKnots n θ' ∧
    ∀ i : Fin n, p (f i) = polarPoint c r (θ i) ∧ p' (f i) = polarPoint c' r' (θ' i)

end FloerLinks.MovePlacement

end
