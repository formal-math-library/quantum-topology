/-
The coordinates about the binding and the new angle.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PairBinding
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.RoundMap

/-!
# The new open book in the coordinates about the binding

The points of the half plane off its boundary are off the old binding, and all but `-i` and `i` are
off the new one.  Away from these two the angle and the page turn are those of the coordinates.

## Main results

* `FurtherProofs.ContactClass.IsPairBook.roundMap_notMem`: the points off the binding.
* `FurtherProofs.ContactClass.IsPairBook.angle_roundMap`, `turn_roundMap`: the angle of the open
  book and the turn of its pages.
-/

open Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n n' : ℕ}
  {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) M n'} {T : Knot.Tube L} {T' : Knot.Tube L'}
  {j : Fin n} {t₀ σ : ℝ}

/-- The points of the half plane off its boundary are not on the old binding. -/
theorem roundMap_notMem (hσ : 0 < σ) {ζ : ℂ} (hi : ζ.im ≠ -40) (θ : ℝ) (i : Fin n) :
    roundMap T j t₀ σ ζ θ ∉ range (L i) := by
  rintro ⟨t, ht⟩
  rw [← T.core] at ht
  have h := (T.injective ht).2.1
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_ne_zero hσ.ne' fun h => hi ?_))
    (Complex.exp_ne_zero _) h.symm
  linarith

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {ρ ρ' : M → ℂ}
  {H H' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {e : Fin n → Fin n'} {a b : Fin n'}

namespace IsPairBook

variable (h : IsPairBook o T ρ H j t₀ σ T' ρ' H' e a b)

include h

/-- **The points off the binding**: all but those on the old binding and over `-i` and `i`. -/
theorem roundMap_notMem (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1) {ζ : ℂ} (hr : |ζ.re| ≤ 36)
    (hi : -40 < ζ.im) (ha : ζ ≠ -Complex.I) (hb : ζ ≠ Complex.I) (θ : ℝ) :
    roundMap T j t₀ σ ζ θ ∉ ⋃ i, range (L' i) := by
  rw [h.mem_binding_iff]
  rintro (h1 | ⟨ζ', θ', h1, h2⟩)
  · obtain ⟨i, h1⟩ := mem_iUnion.1 h1
    exact ContactClass.roundMap_notMem hσ hi.ne' θ i h1
  · have h3 := (eq_of_roundMap_eq hσ hσ1 h2.symm hr hi.le
      (by rcases h1 with rfl | rfl <;> simp) (by rcases h1 with rfl | rfl <;> norm_num)).1
    rcases h1 with rfl | rfl
    · exact hb h3
    · exact ha h3

/-- Away from the new circles the angle is that of the coordinates. -/
theorem angle_roundMap {ζ : ℂ} (h5 : 5 ≤ ‖ζ‖) (h36 : ‖ζ‖ < 36) (θ : ℝ) :
    ρ' (roundMap T j t₀ σ ζ θ) = Complex.exp (θ * Complex.I) := by
  have h1 : Real.smoothTransition (5 - ‖ζ‖ ^ 2 / 4) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by nlinarith)
  have h2 : pairFunction ζ = ((‖ζ‖ ^ 2 - 1 : ℝ) : ℂ) := by
    rw [pairFunction, h1, mul_zero, zero_mul]
    rfl
  have h3 : 0 < ‖ζ‖ ^ 2 - 1 := by nlinarith
  have h4 : pairFunction ζ ≠ 0 := by
    rw [h2]
    exact Complex.ofReal_ne_zero.2 h3.ne'
  rw [h.angle_ring ζ θ h36 h4, h2, Complex.norm_of_nonneg h3.le, mul_div_assoc,
    div_self (Complex.ofReal_ne_zero.2 h3.ne'), mul_one]

/-- Away from the new circles the page turn adds to the angle of the coordinates. -/
theorem turn_roundMap (hT : IsTurnedBook o T ρ H) (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1) {ζ : ℂ}
    (h5 : 5 < ‖ζ‖) (hr : |ζ.re| ≤ 36) (hi : -40 ≤ ζ.im) (hi' : ζ.im ≤ 36) (θ u : ℝ) :
    H' u (roundMap T j t₀ σ ζ θ) = roundMap T j t₀ σ ζ (θ + u) := by
  have h0 : ∀ (ζ' : ℂ) θ', ‖ζ'‖ ≤ 5 → roundMap T j t₀ σ ζ' θ' ≠ roundMap T j t₀ σ ζ θ := by
    intro ζ' θ' h1 h2
    have h3 := (Complex.abs_re_le_norm ζ').trans h1
    have h4 := abs_le.1 ((Complex.abs_im_le_norm ζ').trans h1)
    rw [(eq_of_roundMap_eq hσ hσ1 h2 (h3.trans (by norm_num)) (le_trans (by norm_num) h4.1) hr
        hi).1] at h1
    exact h5.not_ge h1
  have h1 : ‖((σ * (40 + ζ.im) : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ ≤ 1 := by
    rw [norm_mul_exp (mul_nonneg hσ.le (neg_le_iff_add_nonneg'.1 hi))]
    nlinarith
  rw [h.turn_eq u _ h0, roundMap, hT.turn_tube j _ h1, roundMap, Circle.coe_exp]
  congr 2
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

end IsPairBook

end FurtherProofs.ContactClass
