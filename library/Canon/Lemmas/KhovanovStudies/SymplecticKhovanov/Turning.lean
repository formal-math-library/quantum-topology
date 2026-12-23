/-
Monodromy of finitely many points on turning circles.
-/
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.RotatingPoints
import Canon.SymplecticKhovanov.Invariant.Data

/-!
# Monodromy of turning points

Finitely many points of `ℂ` are turned by the angles `a s`, `s ∈ [0, 1]`, back into themselves.
Every monodromy of this family is multiplication by `exp (a i)` on the points, at every distance
from the origin.

## Main results

* `KhovanovStudies.SymplecticKhovanov.eq_mul_of_isMonodromy_turn`.
-/

open Set SymplecticKhovanov SymplecticKhovanov.Models

namespace KhovanovStudies.SymplecticKhovanov

/-- Every monodromy of turning points is the multiplication, on all of them. -/
theorem eq_mul_of_isMonodromy_turn {S : Set ℂ} {a : ℝ} (hS : S.Finite) {Φ : ℂ → ℂ}
    (h : IsMonodromy (rotating S a) Φ) {y : ℂ} (hy : y ∈ S) : Φ y = y * spin a 1 := by
  obtain ⟨h1, -, h⟩ := h
  obtain ⟨c, σ, U, H, Ψ, -, hU, hΨ, he⟩ := h ‖y‖
  have hmem : y * spin a 1 ∈ rotating S a 0 := h1 ▸ mem_image_of_mem (· * spin a 1) hy
  rw [← he y ⟨(rotating_zero S a).symm ▸ hy, by simp⟩, transport_rotating hS hU hy,
    flow_finite (rotating_finite hS a 0) hΨ hmem]

end KhovanovStudies.SymplecticKhovanov
