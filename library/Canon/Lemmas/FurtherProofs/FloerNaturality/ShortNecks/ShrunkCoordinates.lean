/-
Coordinates that are divided twice.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckScale

/-!
# Shrunk coordinates

A coordinate about a point that is divided twice is divided by the product, and the factor is
determined.

## Main results

* `FurtherProofs.FloerNaturality.isShrunkCoordinate_trans`: coordinates divided twice.
* `FurtherProofs.FloerNaturality.eq_of_isShrunkCoordinate`: the factor.
-/

open Metric FloerAnalysis FloerAnalysis.Stab HeegaardFloer

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {c c₁ c₀ : BoundaryCoordinates X 1}
  {l l₁ r : ℝ}

/-- A coordinate that is divided twice. -/
theorem isShrunkCoordinate_trans (h₁ : IsShrunkCoordinate c₁ c₀ r)
    (h : IsShrunkCoordinate c c₁ l₁) : IsShrunkCoordinate c c₀ (r * l₁) where
  pos := mul_pos h₁.pos h.pos
  le_one := mul_le_one₀ h₁.le_one h.pos.le h.le_one
  target := h.target
  target₀ := h₁.target₀
  mem_source x := by
    have hn : ∀ hx : x ∈ (c₁.coord 0).source, ‖c₀.coord 0 x‖ = r * ‖c₁.coord 0 x‖ := fun hx => by
      rw [h₁.coord_eq x hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg h₁.pos.le]
    constructor
    · intro hx
      obtain ⟨hx₁, hl⟩ := (h.mem_source x).1 hx
      refine ⟨((h₁.mem_source x).1 hx₁).1, ?_⟩
      rw [hn hx₁]
      nlinarith [h₁.pos]
    · rintro ⟨hx, hl⟩
      have hx₁ : x ∈ (c₁.coord 0).source := (h₁.mem_source x).2 ⟨hx, by
        nlinarith [h₁.pos, h.le_one]⟩
      rw [hn hx₁] at hl
      exact (h.mem_source x).2 ⟨hx₁, lt_of_mul_lt_mul_left (by linarith) h₁.pos.le⟩
  coord_eq x hx := by
    rw [h₁.coord_eq x ((h.mem_source x).1 hx).1, h.coord_eq x hx]
    push_cast
    ring

/-- The factor is determined. -/
theorem eq_of_isShrunkCoordinate (h : IsShrunkCoordinate c c₀ l)
    (h' : IsShrunkCoordinate c c₀ l₁) : l = l₁ := by
  have h1 : (1 : ℂ) ∈ (c.coord 0).target := h.target ▸ mem_ball_zero_iff.2 (by norm_num)
  have hx := (c.coord 0).map_target h1
  have e := (h.coord_eq _ hx).symm.trans (h'.coord_eq _ hx)
  rw [(c.coord 0).right_inv h1, mul_one, mul_one] at e
  exact_mod_cast e

end FurtherProofs.FloerNaturality

end
