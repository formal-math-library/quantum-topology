/-
Complex conjugation on the ground ring and the constants of the SO(3) theory.
-/
import Canon.WRT.IntegralRing
import Canon.WRT.Pair

/-!
# Complex conjugation on the ground ring of the `SO(3)` theory

At a root of unity `A` of order `2p` complex conjugation inverts `A`.  So it maps the ring `O_p`
to itself and fixes the constant `η = (A² - A⁻²) / √(-p)`.

## Main results

* `FurtherTheorems.IntegralForm.conj_coe_eq_inv`
* `FurtherTheorems.IntegralForm.conj_mem_integralRing`
* `FurtherTheorems.IntegralForm.conj_eta`
-/

noncomputable section

namespace FurtherTheorems.IntegralForm

variable {p : ℕ} {A : ℂˣ} (hp : p ≠ 0) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
include hp hA

/-- Complex conjugation inverts the root of unity `A`. -/
theorem conj_coe_eq_inv : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ) := by
  rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj (hA.norm'_eq_one (by omega))]

/-- Complex conjugation inverts the inverse of the root of unity `A`. -/
theorem conj_coe_inv_eq : starRingEnd ℂ ((A⁻¹ : ℂˣ) : ℂ) = A := by
  rw [← conj_coe_eq_inv hp hA, Complex.conj_conj]

/-- Complex conjugation maps the ring `O_p` to itself. -/
theorem conj_mem_integralRing {x : ℂ} (hx : x ∈ WRT.integralRing p A) :
    starRingEnd ℂ x ∈ WRT.integralRing p A := by
  suffices WRT.integralRing p A ≤ (WRT.integralRing p A).comap (starRingEnd ℂ) from this hx
  refine Subring.closure_le.2 ?_
  rintro z (⟨rfl, hz⟩ | ⟨rfl, h4⟩)
  · have h1 : (A : ℂ) ^ 2 ∈ WRT.integralRing p A := Subring.subset_closure (Or.inl ⟨rfl, hz⟩)
    have h2 : starRingEnd ℂ ((A : ℂ) ^ 2) = ((A : ℂ) ^ 2) ^ (p - 1) := by
      refine mul_left_cancel₀ (pow_ne_zero 2 A.ne_zero) ?_
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hp), ← pow_mul, hA.pow_eq_one,
        map_pow, conj_coe_eq_inv hp hA, ← mul_pow, Units.mul_inv, one_pow]
    show starRingEnd ℂ ((A : ℂ) ^ 2) ∈ WRT.integralRing p A
    exact h2 ▸ pow_mem h1 _
  · show starRingEnd ℂ Complex.I ∈ WRT.integralRing p A
    rw [Complex.conj_I]
    exact neg_mem (Subring.subset_closure (Or.inr ⟨rfl, h4⟩))

/-- The constant `η` is real. -/
theorem conj_eta : starRingEnd ℂ (WRT.eta p A) = WRT.eta p A := by
  rw [WRT.eta, map_div₀, map_sub, map_pow, map_pow, map_mul, conj_coe_eq_inv hp hA,
    conj_coe_inv_eq hp hA, Complex.conj_I, Complex.conj_ofReal, neg_mul, div_neg, ← neg_div,
    neg_sub]

end FurtherTheorems.IntegralForm

end
