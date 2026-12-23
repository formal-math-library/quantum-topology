/-
Loops at a point of a page of an open book whose legs run freely to the binding.
-/
import Canon.Knot.Tube

/-!
# Legs of loops

Loops at the point `w` of a page, which stay near this page, consist of points `q k u` of the page
and heights `t k u`.  Their *legs* are the orbits of the points `q k u` under a flow `Φ` of the
page, which carries them to the binding.  The loops are cut by levels such that the legs that start
near a level do not meet the parts of the loops of about the same height.

## Main definitions

* `FurtherProofs.ContactClass.IsLoopLegs`: the conditions.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The loops `(q k, t k)` at `w` over the page of angle `π` have *clear legs* for the flow `Φ` of
the field `V` and the levels `l 0 < ⋯ < l N`: the legs that leave the loops in the distance `δ` from
a level do not meet the loops in the adjacent slabs, and after the time `s₀` they are in the tubes
of radius `r₀`, where they move against the height. -/
structure IsLoopLegs (π : M → ℂ) (T : Knot.Tube L) (V : (x : M) → TangentSpace (𝓡 3) x)
    (Φ : ℝ → M → M) (w : M) {κ : Type*} (q : κ → ℝ → M) (t : κ → ℝ → ℝ) (N : ℕ) (l : ℕ → ℝ)
    (δ r₀ s₀ : ℝ) : Prop where
  /-- The loops in the page are smooth. -/
  contMDiffAt : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (q k) u
  /-- The loops in the page are immersed. -/
  mfderiv_ne_zero : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (q k) u ≠ 0
  /-- The loops lie in the page. -/
  page : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, q k u ∉ (⋃ i, range (L i)) ∧ π (q k u) = -1
  /-- The loops lie off the thin tubes. -/
  lt_norm : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i p, q k u = T i p → r₀ < ‖p.2‖
  /-- The loops begin at the point. -/
  apply_zero : ∀ k, q k 0 = w
  /-- The loops end at the point. -/
  apply_one : ∀ k, q k 1 = w
  /-- The heights are smooth. -/
  contDiffAt_height : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (t k) u
  /-- The loops begin and end in the page. -/
  height_ends : ∀ k, t k 0 = 0 ∧ t k 1 = 0
  /-- The levels are far from each other. -/
  lt : ∀ i < N, l i + 2 * δ < l (i + 1)
  /-- The point is far from the levels. -/
  lt_abs : ∀ i ≤ N, δ < |l i|
  /-- The loops lie between the first and the last level. -/
  height_mem : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, t k u ∈ Ioo (l 0 + δ) (l N - δ)
  /-- Near the levels the heights are regular. -/
  deriv_ne_zero : ∀ i ≤ N, ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, |t k u - l i| ≤ δ → deriv (t k) u ≠ 0
  /-- Near the levels the legs are transverse to the loops. -/
  eq_zero : ∀ i ≤ N, ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, |t k u - l i| ≤ δ → ∀ a b : ℝ,
    a • (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (q k) u (1 : ℝ)) +
      b • (show EuclideanSpace ℝ (Fin 3) from V (q k u)) = 0 → a = 0 ∧ b = 0
  /-- The slabs are clear. -/
  clear : ∀ i < N, ∀ k k', ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, ∀ s,
    t k u ∈ Icc (l i - δ) (l (i + 1) + δ) → t k' u' ∈ Icc (l i - δ) (l (i + 1) + δ) → 0 ≤ s →
      (s ≠ 0 → ∃ m ≤ N, |t k u - l m| ≤ δ) → Φ s (q k u) = q k' u' →
        s = 0 ∧ (k = k' ∧ u = u' ∨ (u = 0 ∨ u = 1) ∧ (u' = 0 ∨ u' = 1))
  /-- The legs end in the tubes. -/
  foot : ∀ i ≤ N, ∀ k a b, a ≤ b → Icc a b ⊆ Icc 0 1 → (∀ u ∈ Icc a b, |t k u - l i| ≤ δ) →
    ∃ (m : Fin n) (E R : ℝ → ℝ), ∀ u ∈ Icc a b, ContDiffAt ℝ ∞ E u ∧ ContDiffAt ℝ ∞ R u ∧
      deriv E u * deriv (t k) u < 0 ∧
      ∀ᶠ x in 𝓝 u, 0 < R x ∧ R x ≤ r₀ ∧ Φ s₀ (q k x) = T m (E x, -(R x : ℂ))

end FurtherProofs.ContactClass
