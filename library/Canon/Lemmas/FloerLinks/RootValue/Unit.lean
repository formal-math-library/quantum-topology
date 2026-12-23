/-
An integer between two powers of the value of a sphere is one.
-/
import Canon.Lemmas.FloerLinks.RootValue.OneColour

/-!
# Units between powers of the value of a sphere

For two or more pigments the value of a sphere at a pigment is minus the inverse of a polynomial
without constant term, so none of its powers but the zeroth is an integer.  Two root values that
are powers of it and differ by an integer factor are therefore equal.

## Main results

* `FloerLinks.RootValue.eq_one_of_mul_sphereRoot_zpow`: the factor is one.
-/

namespace FloerLinks.RootValue

open GlFoam LinkPoly.FoamEvaluation

variable {N : ℕ}

/-- The product of the differences from a pigment vanishes at the origin. -/
theorem eval_zero_prod_diff (hN : 2 ≤ N) (a : Fin N) :
    MvPolynomial.eval (fun _ : Fin N => (0 : ℤ))
      (∏ j ∈ Finset.univ.erase a, (MvPolynomial.X a - MvPolynomial.X j)) = 0 := by
  obtain ⟨j, hj⟩ : (Finset.univ.erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_fin]
    omega
  rw [map_prod]
  exact Finset.prod_eq_zero hj (by simp)

/-- A positive power of the product of differences, times an integer, is no non-zero integer. -/
theorem eq_zero_of_mul_prod_diff_pow (hN : 2 ≤ N) (a : Fin N) {k : ℕ} (hk : k ≠ 0) {u v : ℤ}
    (h : (u : RatFun (Fin N) ℤ) * (∏ j ∈ Finset.univ.erase a, diagonal ℤ a j) ^ k = v) :
    v = 0 := by
  have h' : (u : MvPolynomial (Fin N) ℤ) *
      (∏ j ∈ Finset.univ.erase a, (MvPolynomial.X a - MvPolynomial.X j)) ^ k = v :=
    IsFractionRing.injective (MvPolynomial (Fin N) ℤ) (RatFun (Fin N) ℤ)
      (by simpa [diagonal, map_prod] using h)
  have e := congrArg (MvPolynomial.eval fun _ : Fin N => (0 : ℤ)) h'
  rw [map_mul, map_pow, eval_zero_prod_diff hN a, zero_pow hk, mul_zero, map_intCast,
    Int.cast_id] at e
  exact e.symm

/-- **The factor is one.** -/
theorem eq_one_of_mul_sphereRoot_zpow (hN : 2 ≤ N) (a : Fin N) {u m n : ℤ}
    (h : (u : RatFun (Fin N) ℤ) * sphereRoot a ^ m = sphereRoot a ^ n) : u = 1 ∧ m = n := by
  have hl := sphereRoot_ne_zero a
  set p := ∏ j ∈ Finset.univ.erase a, diagonal ℤ a j with hp
  have hu : (u : RatFun (Fin N) ℤ) = (-p⁻¹) ^ (n - m) := by
    show _ = sphereRoot a ^ (n - m)
    rw [zpow_sub₀ hl, eq_div_iff (zpow_ne_zero _ hl)]
    exact h
  have hp0 : p ≠ 0 := fun e => hl (by simp [sphereRoot, ← hp, e])
  suffices hnm : n - m = 0 by
    rw [hnm, zpow_zero] at hu
    have hinj : Function.Injective (Int.cast : ℤ → RatFun (Fin N) ℤ) := fun x y e => by
      have e' : (x : MvPolynomial (Fin N) ℤ) = y :=
        IsFractionRing.injective (MvPolynomial (Fin N) ℤ) (RatFun (Fin N) ℤ) (by simpa using e)
      simpa using congrArg (MvPolynomial.eval fun _ : Fin N => (0 : ℤ)) e'
    exact ⟨hinj (by simpa using hu), by omega⟩
  by_contra hne
  have hsign : ∀ k : ℕ, (-p⁻¹) ^ k * p ^ k = ((-1 : ℤ) ^ k : ℤ) := fun k => by
    rw [← mul_pow, neg_mul, inv_mul_cancel₀ hp0]
    push_cast
    rfl
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n - m = -(k : ℤ) := ⟨(m - n).toNat, by omega⟩
    have hk0 : k ≠ 0 := fun e => hne (by omega)
    have hu' : (u : RatFun (Fin N) ℤ) ≠ 0 := by
      rw [hu]
      exact zpow_ne_zero _ (neg_ne_zero.2 (inv_ne_zero hp0))
    rw [hk, zpow_neg, zpow_natCast] at hu
    refine hu' ?_
    have e := eq_zero_of_mul_prod_diff_pow hN a hk0 (u := (-1) ^ k) (v := u) (by
      rw [hu, neg_pow p⁻¹, inv_pow, mul_inv, inv_inv]
      push_cast
      rw [← inv_pow, inv_neg, inv_one])
    rw [e, Int.cast_zero]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n - m = (k : ℤ) := ⟨(n - m).toNat, by omega⟩
    have hk0 : k ≠ 0 := fun e => hne (by omega)
    rw [hk, zpow_natCast] at hu
    have e := eq_zero_of_mul_prod_diff_pow hN a hk0 (u := u) (v := (-1) ^ k) (by
      rw [hu]
      exact hsign k)
    exact pow_ne_zero k (by norm_num : (-1 : ℤ) ≠ 0) e

end FloerLinks.RootValue
