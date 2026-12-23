/-
Closed curves over a page of an open book whose legs run freely to the binding.
-/
import Canon.Knot.Tube

/-!
# Leg systems

A closed curve near a page of an open book consists of points `q u` of the page and heights `t u`.
Its *legs* are the orbits of the points `q u` under a flow `Φ` of the page, which carries them to
the binding.  In a leg system the legs that start near certain levels do not meet the part of the
curve of about the same height.  At exceptional parameters, far from the levels, the curve may rest
or have double points.

## Main definitions

* `FurtherProofs.ContactClass.IsLegSystem`: the conditions.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The closed curve `(q, t)` over the page of angle `π` is a *leg system* for the flow `Φ` of the
field `V` and the levels `l 0 < ⋯ < l N`: the legs that leave the curve near a level, that is, in
the distance `δ` from it, do not meet the curve in the adjacent slabs, and after the time `s₀` they
are in the tubes of radius `r₀`, where they move against the height.  The parameters in `O` are
exceptional. -/
structure IsLegSystem (π : M → ℂ) (T : Knot.Tube L) (V : (x : M) → TangentSpace (𝓡 3) x)
    (Φ : ℝ → M → M) (q : ℝ → M) (t : ℝ → ℝ) (N : ℕ) (l : ℕ → ℝ) (δ r₀ s₀ : ℝ)
    (O : Set ℝ) : Prop where
  /-- The curve in the page is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ q
  /-- The curve in the page is closed. -/
  periodic : ∀ u, q (u + 2 * Real.pi) = q u
  /-- The curve in the page is immersed. -/
  mfderiv_ne_zero : ∀ u ∉ O, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) q u ≠ 0
  /-- The curve lies in the page. -/
  page : ∀ u, q u ∉ (⋃ i, range (L i)) ∧ π (q u) = -1
  /-- The curve lies off the tubes. -/
  lt_norm : ∀ u k p, q u = T k p → r₀ < ‖p.2‖
  /-- The height is smooth. -/
  contDiff_height : ContDiff ℝ ∞ t
  /-- The height is periodic. -/
  height_add : ∀ u, t (u + 2 * Real.pi) = t u
  /-- The levels are far from each other. -/
  lt : ∀ i < N, l i + 2 * δ < l (i + 1)
  /-- The curve lies between the first and the last level. -/
  height_mem : ∀ u, t u ∈ Ioo (l 0 + δ) (l N - δ)
  /-- The exceptional points are far from the levels. -/
  lt_abs : ∀ i ≤ N, ∀ u ∈ O, δ < |t u - l i|
  /-- Near the levels the height is regular. -/
  deriv_ne_zero : ∀ i ≤ N, ∀ u, |t u - l i| ≤ δ → deriv t u ≠ 0
  /-- Near the levels the legs are transverse to the curve. -/
  eq_zero : ∀ i ≤ N, ∀ u, |t u - l i| ≤ δ → ∀ a b : ℝ,
    a • (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) q u (1 : ℝ)) +
      b • (show EuclideanSpace ℝ (Fin 3) from V (q u)) = 0 → a = 0 ∧ b = 0
  /-- The slabs are clear. -/
  clear : ∀ i < N, ∀ u u' s, t u ∈ Icc (l i - δ) (l (i + 1) + δ) →
    t u' ∈ Icc (l i - δ) (l (i + 1) + δ) → 0 ≤ s → (s ≠ 0 → ∃ k ≤ N, |t u - l k| ≤ δ) →
      Φ s (q u) = q u' → s = 0 ∧ ((∃ k : ℤ, u' = u + k * (2 * Real.pi)) ∨ u ∈ O ∧ u' ∈ O)
  /-- The legs end in the tubes. -/
  foot : ∀ i ≤ N, ∀ a b, a ≤ b → (∀ u ∈ Icc a b, |t u - l i| ≤ δ) →
    ∃ (k : Fin n) (E R : ℝ → ℝ), ∀ u ∈ Icc a b, ContDiffAt ℝ ∞ E u ∧ ContDiffAt ℝ ∞ R u ∧
      deriv E u * deriv t u < 0 ∧
      ∀ᶠ x in 𝓝 u, 0 < R x ∧ R x ≤ r₀ ∧ Φ s₀ (q x) = T k (E x, -(R x : ℂ))

end FurtherProofs.ContactClass
