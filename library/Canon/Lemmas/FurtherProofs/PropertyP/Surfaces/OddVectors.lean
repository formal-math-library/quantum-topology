/-
Pairs of vectors of a symplectic lattice with an odd product.
-/
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.RigidForm

/-!
# Pairs of vectors with an odd product

The isometries of the standard symplectic lattice are transitive, modulo two, on the pairs of
vectors with an odd product.

## Main results

* `FurtherProofs.PropertyP.exists_isometry_of_odd`
-/

open Surface.Johnson (Homology form)
open StableMappingClass.Unimodular (form_self isometries exists_isometry_transvection)

noncomputable section

namespace FurtherProofs.PropertyP

variable {g : ℕ} {x y x' y' : Homology g}

private theorem form_swap (x y : Homology g) : form y x = -form x y := by
  have := form_self (x + y)
  simp only [map_add, LinearMap.add_apply, form_self] at this
  linarith

/-- A transvection carries a vector to another one, modulo two, if their product is odd. -/
private theorem exists_transvection (h : Odd (form x y)) :
    ∃ A ∈ isometries (form (g := g)), (∃ u, A x = y + (2 : ℤ) • u) ∧
      ∀ z, Even (form (y - x) z) → ∃ u, A z = z + (2 : ℤ) • u := by
  obtain ⟨A, hA, hAz⟩ := exists_isometry_transvection (y - x) 1
  refine ⟨A, hA, ?_, fun z ⟨k, hk⟩ => ⟨k • (y - x), ?_⟩⟩
  · obtain ⟨k, hk⟩ := h
    refine ⟨-(k + 1) • (y - x), ?_⟩
    rw [hAz, map_sub, LinearMap.sub_apply, form_self, form_swap x y, hk]
    module
  · rw [hAz, hk]
    module

/-- **The isometries are transitive, modulo two, on pairs with an odd product.** -/
theorem exists_isometry_of_odd (h : Odd (form x y)) (h' : Odd (form x' y')) :
    ∃ A ∈ isometries (form (g := g)),
      (∃ u, A x = x' + (2 : ℤ) • u) ∧ ∃ u, A y = y' + (2 : ℤ) • u := by
  have hmul : ∀ {A B : Homology g ≃ₗ[ℤ] Homology g} {p q r : Homology g},
      (∃ u, A p = q + (2 : ℤ) • u) → (∃ u, B q = r + (2 : ℤ) • u) →
        ∃ u, (B * A) p = r + (2 : ℤ) • u := by
    rintro A B p q r ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨v + B u, by rw [LinearEquiv.mul_apply, hu, map_add, hv, map_smul]; module⟩
  obtain ⟨A, hA, hAx⟩ : ∃ A ∈ isometries (form (g := g)), ∃ u, A x = x' + (2 : ℤ) • u := by
    have key : ∀ z, Odd (form x z) → Odd (form z x') →
        ∃ A ∈ isometries (form (g := g)), ∃ u, A x = x' + (2 : ℤ) • u := fun z h1 h2 => by
      obtain ⟨A, hA, hAx, -⟩ := exists_transvection h1
      obtain ⟨B, hB, hBx, -⟩ := exists_transvection h2
      exact ⟨B * A, mul_mem hB hA, hmul hAx hBx⟩
    by_cases h0 : Odd (form x y')
    · exact key y' h0 (by rw [form_swap]; exact h'.neg)
    by_cases h1 : Odd (form y x')
    · exact key y h h1
    refine key (y + y') ?_ ?_
    · rw [map_add]
      exact h.add_even (Int.not_odd_iff_even.1 h0)
    · rw [map_add, LinearMap.add_apply, form_swap x' y']
      exact (Int.not_odd_iff_even.1 h1).add_odd h'.neg
  have h1 : Odd (form x' (A y)) := by
    obtain ⟨u, hu⟩ := hAx
    have := hA x y
    rw [hu, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
    rw [eq_sub_of_add_eq this]
    exact h.sub_even (even_two_mul _)
  have key : ∀ {z w : Homology g}, Odd (form z w) → Odd (form x' z) → Odd (form x' w) →
      ∃ B ∈ isometries (form (g := g)), (∃ u, B x' = x' + (2 : ℤ) • u) ∧
        ∃ u, B z = w + (2 : ℤ) • u := fun {z w} h2 h3 h4 => by
    obtain ⟨B, hB, hBz, hBx⟩ := exists_transvection h2
    refine ⟨B, hB, hBx _ ?_, hBz⟩
    rw [form_swap x', map_sub]
    exact (h4.sub_odd h3).neg
  obtain ⟨B, hB, hBx, hBy⟩ : ∃ B ∈ isometries (form (g := g)),
      (∃ u, B x' = x' + (2 : ℤ) • u) ∧ ∃ u, B (A y) = y' + (2 : ℤ) • u := by
    by_cases h2 : Odd (form (A y) y')
    · exact key h2 h1 h'
    have h3 : Odd (form x' (A y + x')) := by rwa [map_add, form_self, add_zero]
    obtain ⟨B, hB, hBx, hBy⟩ := key (z := A y) (w := A y + x')
      (by rw [map_add, form_self, zero_add, form_swap x']; exact h1.neg) h1 h3
    obtain ⟨C, hC, hCx, hCy⟩ := key (z := A y + x') (w := y')
      (by
        rw [map_add, LinearMap.add_apply]
        exact (Int.not_odd_iff_even.1 h2).add_odd h') h3 h'
    exact ⟨C * B, mul_mem hC hB, hmul hBx hCx, hmul hBy hCy⟩
  exact ⟨B * A, mul_mem hB hA, hmul hAx hBx, hBy⟩

end FurtherProofs.PropertyP
