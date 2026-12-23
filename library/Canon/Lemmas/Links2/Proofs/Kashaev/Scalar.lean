/-
Kashaev's invariant as the scalar of an operator.
-/
import Canon.Lemmas.Links2.Proofs.Kashaev.BraidWord

/-!
# Kashaev's invariant as a scalar

A braid word is closed up except for its first strand.  The operator that is left is a multiple of
the identity, and Kashaev's invariant is the multiple, freed of a factor for the exponent sum.
-/

open YangBaxter

namespace Kashaev

/-- **Kashaev's invariant is the scalar of the braid.**  For `N ≥ 1` and a word `w` on at least one
strand, with exponent sum `e`, it is the number `z` for which `w`, closed up by `μ_K` except for the
first strand, is `(-s) ^ e * z` times the identity. -/
theorem invariant_eq_iff_oneTangle {N m : ℕ} (hN : N ≠ 0) (hm : m ≠ 0)
    (w : List (Fin (m - 1) × Bool)) {z : ℂ} :
    invariant N m w = z ↔ oneTangle (rMatrix N) (rMatrix N)⁻¹ (mu N) m w =
      ((-s N) ^ wordExponent w * z) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  obtain ⟨c, hc⟩ :=
    Published2.Links.Kashaev.exists_oneTangle_eq_smul_one (Nat.pos_of_ne_zero hN) w
  have : NeZero N := ⟨hN⟩
  have hs : (-s N) ^ wordExponent w ≠ 0 := zpow_ne_zero _ (neg_ne_zero.2 (Complex.exp_ne_zero _))
  have h : invariant N (n + 1) w = ((-s N) ^ wordExponent w)⁻¹ * c := by
    rw [invariant, hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, zpow_neg,
      mul_assoc, mul_comm c, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hN)]
  rw [h, hc, (smul_left_injective ℂ (one_ne_zero (α := Matrix (Fin N) (Fin N) ℂ))).eq_iff,
    inv_mul_eq_iff_eq_mul₀ hs]

end Kashaev
