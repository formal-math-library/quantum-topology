/-
The possible rates of necks around surfaces of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Spectrum
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Rate
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Rates of necks of genus two

If four further insertions multiply the numbers by `R` or `-R`, then the numbers are sums of
exponentials whose rates are zero or eighth roots of `R ^ 2`.

## Main definitions

* `FurtherProofs.PropertyP.rateSet R`: these rates.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.HasRate.sequenceForm_eq_zero`
-/

open scoped Manifold
open Set Polynomial

noncomputable section

namespace FurtherProofs.PropertyP

/-- The possible rates of a neck of genus two: zero and the eighth roots of `R ^ 2`. -/
def rateSet (R : ℚ) : Finset ℂ := (X * (X ^ 8 - C ((R : ℂ) ^ 2))).roots.toFinset

variable {R : ℚ}

theorem mem_rateSet {r : ℂ} : r ∈ rateSet R ↔ r = 0 ∨ r ^ 8 = (R : ℂ) ^ 2 := by
  have h : (X * (X ^ 8 - C ((R : ℂ) ^ 2))) ≠ 0 :=
    mul_ne_zero X_ne_zero (X_pow_sub_C_ne_zero (by norm_num) _)
  rw [rateSet, Multiset.mem_toFinset, mem_roots h]
  simp [sub_eq_zero]

theorem prod_rateSet (hR : R ≠ 0) :
    ∏ r ∈ rateSet R, (X - C r) = X * (X ^ 8 - C ((R : ℂ) ^ 2)) := by
  have h1 : (R : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Rat.cast_ne_zero.2 hR)
  have h2 : (X * (X ^ 8 - C ((R : ℂ) ^ 2))).Separable := by
    refine separable_X.mul (separable_X_pow_sub_C _ (by norm_num) h1)
      ⟨C ((R : ℂ) ^ 2)⁻¹ * X ^ 7, -C ((R : ℂ) ^ 2)⁻¹, ?_⟩
    have h3 : C ((R : ℂ) ^ 2)⁻¹ * C ((R : ℂ) ^ 2) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ h1, C_1]
    linear_combination h3
  rw [rateSet, Finset.prod, Multiset.toFinset_val, (nodup_roots h2).dedup]
  exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic
    (monic_X.mul (monic_X_pow_sub_C _ (by norm_num)))).symm

/-- **The numbers are sums of exponentials.** -/
theorem SurfaceNeck.HasRate.sequenceForm_eq_zero {K : SurfaceNeck} {n : Counting}
    (h : K.HasRate n R) (hR : R ≠ 0) {X : TwistedSpace} {k : K.piece → X.toPiece}
    (hk : Piece.IsPart k) (hX : X.IsConnected) {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlk : ∀ p ∈ l, Disjoint p.zeros (range k)) (p : ℂ[X]) :
    sequenceForm (fun m => n X (K.places hk m ++ l)) ((∏ r ∈ rateSet R, (Polynomial.X - C r)) * p) =
      0 := by
  obtain ⟨c, hc, h1⟩ := h hk hX
  have h2 : c ^ 2 = R ^ 2 := by rw [← hc, sq_abs]
  have h3 : ∀ m, (n X (K.places hk (m + 9) ++ l) : ℂ) =
      (R : ℂ) ^ 2 * n X (K.places hk (m + 1) ++ l) := fun m => by
    have h4 : (n X (K.places hk (m + 9) ++ l) : ℚ) = R ^ 2 * n X (K.places hk (m + 1) ++ l) := by
      rw [h1 l hl hlk (m + 4), h1 l hl hlk m, ← h2, sq, mul_assoc]
    exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) h4
  rw [prod_rateSet hR]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
  | monomial m a =>
    have h4 : Polynomial.X * (Polynomial.X ^ 8 - C ((R : ℂ) ^ 2)) * monomial m a =
        a • (Polynomial.X ^ (m + 9) - (R : ℂ) ^ 2 • Polynomial.X ^ (m + 1)) := by
      rw [← C_mul_X_pow_eq_monomial, smul_eq_C_mul, smul_eq_C_mul]
      ring
    rw [h4, map_smul, map_sub, map_smul, sequenceForm_X_pow, sequenceForm_X_pow, h3, smul_eq_mul,
      smul_eq_mul, sub_self, mul_zero]

end FurtherProofs.PropertyP
