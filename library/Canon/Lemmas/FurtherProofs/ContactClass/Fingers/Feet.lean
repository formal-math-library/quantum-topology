/-
The feet of the legs at the nodes of a closed curve, and displacements of the binding.
-/
import Canon.Knot.Tube

/-!
# Feet

The legs of a closed curve over a page end in the tubes about the binding.  The legs near a node
reach an arc of the binding, their feet.  The binding is displaced so that the fingers at the nodes
reach over it: at a foot it goes in the direction of the finger that runs along the leg.

## Main definitions

* `FurtherProofs.ContactClass.IsFeet`: the feet of the legs near the nodes.
* `FurtherProofs.ContactClass.IsDisplacement`: a displacement of the binding.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The legs near the node `b k` end in the tube `ι k`: after the time `s₀` the leg of `q u` is at
the place `E k u` of the binding, in the distance `R k u`.  At these places the phases `ψ` are those
of the fingers, which run along the leg of `q u` at the parameter `2 * b k - u`. -/
structure IsFeet (T : Knot.Tube L) (Φ : ℝ → M → M) (q : ℝ → M) (t Θ : ℝ → ℝ) (b ρ : ℤ → ℝ)
    (r s₀ : ℝ) (ι : ℤ → Fin n) (E R : ℤ → ℝ → ℝ) (ψ : Fin n → ℝ → ℝ) : Prop where
  /-- The places are smooth. -/
  contDiffAt_place : ∀ k u, |u - b k| ≤ 4 * ρ k → ContDiffAt ℝ ∞ (E k) u
  /-- The distances are smooth. -/
  contDiffAt_dist : ∀ k u, |u - b k| ≤ 4 * ρ k → ContDiffAt ℝ ∞ (R k) u
  /-- The places move against the height. -/
  deriv_mul_neg : ∀ k u, |u - b k| ≤ 4 * ρ k → deriv (E k) u * deriv t u < 0
  /-- The places and the distances. -/
  eventually_eq : ∀ k u, |u - b k| ≤ 4 * ρ k → ∀ᶠ x in 𝓝 u, 0 < R k x ∧ R k x ≤ r ∧
    Φ s₀ (q x) = T (ι k) (E k x, -(R k x : ℂ))
  /-- The phases are smooth. -/
  contDiff_phase : ∀ i, ContDiff ℝ ∞ (ψ i)
  /-- The phases are periodic. -/
  phase_add : ∀ i e, ψ i (e + 2 * Real.pi) = ψ i e
  /-- The phases are small. -/
  abs_phase_lt : ∀ i e, |ψ i e| < 1 / 4
  /-- The phases are those of the fingers. -/
  phase_eq : ∀ k u, |u - b k| ≤ 4 * ρ k →
    ∀ᶠ x in 𝓝 u, ψ (ι k) (E k x) = Θ (2 * b k - x)

/-- The immersion `f` *displaces* the tubes of radius `8 ε` by the length `ε`, in the direction of
the phases `ψ`, and rests off the tubes of radius `16 ε`. -/
structure IsDisplacement (T : Knot.Tube L) (ψ : Fin n → ℝ → ℝ) (ε : ℝ) (β : ℝ → ℝ) (f : M → M) :
    Prop where
  /-- The length is positive. -/
  pos : 0 < ε
  /-- The displacement is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 3) ∞ f
  /-- The displacement separates points. -/
  injective : Injective f
  /-- The displacement is an immersion. -/
  injective_mfderiv : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) f x)
  /-- The factor is smooth. -/
  contDiff : ContDiff ℝ ∞ β
  /-- The factor is at most one. -/
  mem : ∀ s, β s ∈ Icc (0 : ℝ) 1
  /-- In the thin tubes the factor is one. -/
  eq_one : ∀ s ≤ 8 * ε, β s = 1
  /-- Far from the binding the factor is zero. -/
  eq_zero : ∀ s, 16 * ε ≤ s → β s = 0
  /-- The displacement in the tubes. -/
  apply_tube : ∀ i e (w : ℂ), f (T i (e, w)) =
    T i (e, w + β ‖w‖ * (ε * Complex.exp (ψ i e * Complex.I)))
  /-- Far from the binding nothing moves. -/
  apply_eq_self : ∀ x, (∀ i e w, x = T i (e, w) → 16 * ε ≤ ‖w‖) → f x = x

end FurtherProofs.ContactClass
