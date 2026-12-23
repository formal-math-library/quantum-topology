/-
Lemmas only: rectangles at real positions give a tiled surface of a diagram.
-/
import Canon.Lemmas.Grid.TileSurface.Acyclic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic

/-!
# Tiles at real positions

The columns of a diagram stand at increasing real positions `α`, its rows at `β`.  A family of
rectangles of the plane whose sides are on these lines, with no decoration and no corner of a
rectangle strictly inside one of them and with signed corners adding up to `X - O`, is a tiled
surface of the diagram.

* `Grid.Diagram.exists_isTiling_of_positions`: the tiles.
-/

open Set

namespace Grid.Diagram

variable {n : ℕ} (G : Diagram n) {α β : Fin n → ℝ} {ι : Type*} [Fintype ι]

open Classical in
/-- **Rectangles at real positions give a tiled surface**: their sides stand on the lines `α` and
`β`, their interiors contain no decoration and no corner, and their signed corners add up to
`X - O`. -/
theorem exists_isTiling_of_positions (hα : StrictMono α) (hβ : StrictMono β)
    {x₀ x₁ y₀ y₁ : ι → ℝ} (σ : ι → ℤˣ) (hx : ∀ t, x₀ t < x₁ t) (hy : ∀ t, y₀ t < y₁ t)
    (hx₀ : ∀ t, x₀ t ∈ range α) (hx₁ : ∀ t, x₁ t ∈ range α) (hy₀ : ∀ t, y₀ t ∈ range β)
    (hy₁ : ∀ t, y₁ t ∈ range β)
    (hX : ∀ t i, α i ∈ Ioo (x₀ t) (x₁ t) → β (G.X i) ∉ Ioo (y₀ t) (y₁ t))
    (hO : ∀ t i, α i ∈ Ioo (x₀ t) (x₁ t) → β (G.O i) ∉ Ioo (y₀ t) (y₁ t))
    (hcorner : ∀ t t', ∀ u ∈ ({x₀ t', x₁ t'} : Set ℝ), ∀ v ∈ ({y₀ t', y₁ t'} : Set ℝ),
      u ∈ Ioo (x₀ t) (x₁ t) → v ∉ Ioo (y₀ t) (y₁ t))
    (hsum : ∀ i j, ∑ t, (σ t : ℤ) *
        ((if x₀ t = α i ∧ y₀ t = β j then 1 else 0) + (if x₁ t = α i ∧ y₁ t = β j then 1 else 0) -
          (if x₀ t = α i ∧ y₁ t = β j then 1 else 0) -
          (if x₁ t = α i ∧ y₀ t = β j then 1 else 0)) =
      (if G.X i = j then 1 else 0) - (if G.O i = j then 1 else 0)) :
    ∃ T : ι → RectB n, G.IsTiling T σ ∧ ∀ t, α (T t).left = x₀ t ∧ α (T t).right = x₁ t ∧
      β (T t).bottom = y₀ t ∧ β (T t).top = y₁ t := by
  choose l hl using hx₀
  choose r hr using hx₁
  choose b hb using hy₀
  choose u hu using hy₁
  have hlr : ∀ t, l t < r t := fun t => hα.lt_iff_lt.1 (by rw [hl, hr]; exact hx t)
  have hbu : ∀ t, b t < u t := fun t => hβ.lt_iff_lt.1 (by rw [hb, hu]; exact hy t)
  let T : ι → RectB n := fun t => ⟨l t, r t, b t, u t, (hlr t).ne, (hbu t).ne⟩
  have hin : ∀ t p, InTileBlock (T t) p →
      α p.1 ∈ Ioo (x₀ t) (x₁ t) ∧ β p.2 ∈ Ioo (y₀ t) (y₁ t) := by
    intro t p h
    obtain ⟨h1, h2⟩ := h
    rcases h1 with h1 | ⟨h1, -⟩
    · rcases h2 with h2 | ⟨h2, -⟩
      · rw [← hl t, ← hr t, ← hb t, ← hu t]
        exact ⟨⟨hα h1.1, hα h1.2⟩, ⟨hβ h2.1, hβ h2.2⟩⟩
      · exact absurd h2 (hbu t).le.not_gt
    · exact absurd h1 (hlr t).le.not_gt
  refine ⟨T, ⟨fun t i h => hX t i (hin t _ h).1 (hin t _ h).2,
    fun t i h => hO t i (hin t _ h).1 (hin t _ h).2, fun t t' p hp h => ?_, fun p => ?_⟩,
    fun t => ⟨hl t, hr t, hb t, hu t⟩⟩
  · obtain ⟨hu', hv'⟩ := hin t p h
    refine hcorner t t' (α p.1) ?_ (β p.2) ?_ hu' hv'
    · rw [← hl t', ← hr t']
      rcases hp with rfl | rfl | rfl | rfl <;> simp [T]
    · rw [← hb t', ← hu t']
      rcases hp with rfl | rfl | rfl | rfl <;> simp [T]
  · refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) (hsum p.1 p.2)
    have e : ∀ i j, (x₀ t = α i ↔ l t = i) ∧ (x₁ t = α i ↔ r t = i) ∧
        (y₀ t = β j ↔ b t = j) ∧ (y₁ t = β j ↔ u t = j) := fun i j =>
      ⟨by rw [← hl t, hα.injective.eq_iff], by rw [← hr t, hα.injective.eq_iff],
        by rw [← hb t, hβ.injective.eq_iff], by rw [← hu t, hβ.injective.eq_iff]⟩
    obtain ⟨e1, e2, e3, e4⟩ := e p.1 p.2
    simp only [e1, e2, e3, e4, cornerChain, cornerSum, T, Prod.ext_iff]

end Grid.Diagram
