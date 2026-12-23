/-
Closed curves that reach over the binding of an open book in fingers.
-/
import Canon.Knot.Tube

/-!
# Fingered curves

A closed curve reaches over the binding of an open book in fingers, and between the fingers it runs
in pages near the page of angle `π`.  At the fingers the phase of the curve is a function of the
place on the binding.

## Main definitions

* `FurtherProofs.ContactClass.IsFingered`: the conditions.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The closed curve `γ` is *fingered*: between the parameters `p k` and `q k` it reaches over the
binding, and between `q k` and `p (k + 1)` it runs in the page of angle `-exp (i θ k)`.  The phases
`ψ` are given along the binding. -/
structure IsFingered (π : M → ℂ) (T : Knot.Tube L) (γ : ℝ → M) (ψ : Fin n → ℝ → ℝ) (ε : ℝ) (m : ℕ)
    (p q θ : ℤ → ℝ) : Prop where
  /-- There are fingers. -/
  pos : 0 < m
  /-- The beginnings of the fingers are periodic. -/
  left_add : ∀ k, p (k + m) = p k + 2 * Real.pi
  /-- The ends of the fingers are periodic. -/
  right_add : ∀ k, q (k + m) = q k + 2 * Real.pi
  /-- The fingers are intervals. -/
  left_lt : ∀ k, p k < q k
  /-- The fingers follow each other. -/
  right_lt : ∀ k, q k < p (k + 1)
  /-- The radius is positive. -/
  radius_pos : 0 < ε
  /-- The radius is small. -/
  radius_le : 2 * ε ≤ 1
  /-- The phases are smooth. -/
  contDiff_phase : ∀ i, ContDiff ℝ ∞ (ψ i)
  /-- The phases are periodic. -/
  phase_add : ∀ i e, ψ i (e + 2 * Real.pi) = ψ i e
  /-- The phases are small. -/
  abs_phase_lt : ∀ i e, |ψ i e| < 1 / 4
  /-- A finger reaches over the binding. -/
  finger : ∀ k, ∀ u ∈ Icc (p k) (q k), ∃ (i : Fin n) (e σ : ℝ → ℝ), ContDiffAt ℝ ∞ e u ∧
    ContDiffAt ℝ ∞ σ u ∧
    (∀ᶠ x in 𝓝 u, γ x = T i (e x, σ x * Complex.exp (ψ i (e x) * Complex.I))) ∧
    (u ∈ Ioo (p k) (q k) → 0 < σ u ∧ σ u < ε) ∧
    (u = p k ∨ u = q k → σ u = 0 ∧ deriv σ u ≠ 0)
  /-- Between the fingers the curve runs in pages. -/
  page : ∀ k, ∀ u ∈ Ioo (q k) (p (k + 1)), γ u ∉ (⋃ i, range (L i)) ∧
    π (γ u) = -Complex.exp (θ k * Complex.I)
  /-- Between the fingers the phases near the curve are constant. -/
  phase_eq : ∀ k, ∀ u ∈ Icc (q k) (p (k + 1)), ∀ i e w, γ u = T i (e, w) → ‖w‖ < 2 * ε →
    ∀ᶠ x in 𝓝 e, ψ i x = θ k

end FurtherProofs.ContactClass
