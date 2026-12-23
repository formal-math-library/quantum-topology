/-
The coefficients of the correlators in a local coordinate.
-/
import Canon.Lemmas.Homfly.TorusKnot.FramedValue

/-!
# The correlators in a local coordinate

A local coordinate is `ξ = ζ / κ` with `κ^P = l^(Q - P)`, so `κ^(P w)` is the power of `l` that
separates a correlator from its expansion coefficient.

## Main results

* `Homfly.TorusKnot.coeff_orderedCorrelator_eq_scale`: the correlators through the scale.
-/

noncomputable section

open SymmetricFunction

namespace Homfly.TorusKnot

/-- The coefficient of a correlator is the product of `κ^(P w) / w` times the expansion
coefficient of the exponents `P w`. -/
theorem coeff_orderedCorrelator_eq_scale {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (l : ℂˣ) {κ : ℂ}
    (hκ : κ ^ P = (l : ℂ) ^ ((Q : ℤ) - P)) (g : ℕ) {h : ℕ} (w : Fin (h + 1) → ℕ+) :
    (orderedCorrelator (colouredTorusKnot P Q l) w).coeff (2 * (g : ℤ) - 2 + (h + 1 : ℕ)) =
      (∏ i, κ ^ (P * (w i : ℕ)) / ((w i : ℕ) : ℂ)) *
        expansionCoeff ((Q : ℂ) / P) l ((l : ℂ) ^ 2) g ((P.toPNat hP * w 0 : ℕ+) : ℕ)
          (List.ofFn fun i => P.toPNat hP * w i.succ) := by
  obtain ⟨w₀, w, rfl⟩ : ∃ (w₀ : ℕ+) (v : Fin h → ℕ+), w = Fin.cons w₀ v :=
    ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
  rw [coeff_orderedCorrelator hP hQ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hcast : (((P.toPNat hP * w₀ : ℕ+) : ℕ) : ℤ) = (P : ℤ) * (w₀ : ℕ) := by
    rw [PNat.mul_coe, Nat.cast_mul]
    rfl
  have hκw : ∀ x : ℕ, κ ^ (P * x) = (l : ℂ) ^ (Q * x) * ((l : ℂ) ^ (P * x))⁻¹ := fun x => by
    rw [pow_mul, hκ, zpow_sub₀ l.ne_zero, zpow_natCast, zpow_natCast, div_pow, ← pow_mul,
      ← pow_mul, div_eq_mul_inv]
  have hexp : (P : ℤ) * (w₀ : ℕ) + ∑ i, (P : ℤ) * (w i : ℕ) =
      ((∑ i : Fin (h + 1), P * ((Fin.cons w₀ w : Fin (h + 1) → ℕ+) i : ℕ) : ℕ) : ℤ) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    push_cast
    rfl
  rw [hcast]
  congr 1
  rw [hexp, zpow_neg, zpow_natCast, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hκw]
  ring

end Homfly.TorusKnot
