/-
Collars of the first annulus in which the upper circles are straight.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Collar
import Canon.Lemmas.BorderedFloer.GeometricTwist.Code

/-!
# Straight collars

In a straight collar the upper circles of a bordered code run along the fibres of the thickened
loop of the vertical axis through the crossings on it, which follow each other at increasing
heights.  The two directions of the collar are then those of the code at each crossing: forwards
along the loop, and to the left of it on the side where the second loop sets out.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsStraight`: the straight collars.
-/

open Set Topology BorderedFloer BorderedFloer.GeometricTwist

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] {g m n : ℕ} {bd : Set M} {φ : ℝ × ℝ → M} {C U : Set M}
  {D : Fin g → Metric.closedBall (0 : ℂ) 1 → M} {G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M} {w : ℝ}
  {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {P : Finset (Fin m × ZMod 4)}

/-- The upper circles `b` are the fibres of the collar at the heights `θ 1, …, θ n`, and the
crossings `pt` of the loop `s` have there the charts `c`. -/
structure IsStraight (W : AnnulusCollar bd φ C U D G w) (b : Fin (g + 1) → Circle → M)
    (pt : Fin m → M) (c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ)
    (s : TwistSite p₀ edge low P n) (θ : ℕ → ℝ) : Prop where
  /-- The heights increase. -/
  strictMonoOn : StrictMonoOn θ (Iic (n + 1))
  /-- The first is that of the extra point. -/
  zero : θ 0 = 0
  /-- The last is a period later. -/
  succ_last : θ (n + 1) = 1
  /-- The crossings lie at the heights. -/
  apply_pt : ∀ k ≤ n,
    W.toFun (Circle.exp (2 * Real.pi * θ k), ⟨0, by norm_num, by norm_num⟩, 0) = pt (s.pt k)
  /-- The upper circles are the fibres. -/
  mem_upper_iff : ∀ (u : Circle) (x : Icc (-1 : ℝ) 1), W.toFun (u, x, 0) ∈ ⋃ j, range (b j) ↔
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ u = Circle.exp (2 * Real.pi * θ k)
  /-- The forward end of each crossing points up the collar. -/
  forward : ∀ k ≤ n, ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
    W.toFun (Circle.exp (2 * Real.pi * (θ k + t)), ⟨0, by norm_num, by norm_num⟩, 0) =
      (((c (s.pt k)).symm (r * Complex.I ^ (s.dir k).val) : ↥(C ∩ U)) : M)
  /-- The end after it points to the left. -/
  left : ∀ k, 1 ≤ k → k ≤ n → ∃ ε > 0, ∀ x : Icc (-1 : ℝ) 1, (x : ℝ) ∈ Ioo (0 : ℝ) ε →
    ∃ r ∈ Ioo (0 : ℝ) 1, W.toFun (Circle.exp (2 * Real.pi * θ k), x, 0) =
      (((c (s.pt k)).symm (r * Complex.I ^ (s.dir k + 1).val) : ↥(C ∩ U)) : M)

end FloerTheory.BorderedUniqueness
