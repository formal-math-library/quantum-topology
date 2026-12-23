import Canon.Lemmas.LinkPoly.PlatFunctionals
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The exchange rules over Laurent polynomials in the fourth root of the Jones variable

With `x = q^(1/4)` the variable of `LaurentPolynomial ℤ`, functionals with the exchange rules at
`q = x^4` and the values of the standard torus at a point give the Jones polynomial of the plat
closure, read in `x` (`LinkPoly.mul_jones_eq_T_mul_altSum`).
-/

noncomputable section

namespace LinkPoly

open LaurentPolynomial

open TemperleyLieb.VertexModel hiding T

variable {n : ℕ} {M : Type*} {σ : Fin (2 * n - 1) → Equiv.Perm M}
  {ψ : Finset (Fin (2 * n)) → M → LaurentPolynomial ℤ}

/-- **The Jones polynomial of a plat closure in `x = q^(1/4)`** from functionals with the exchange
rules. -/
theorem mul_jones_eq_T_mul_altSum (h : ExchangeRules (T 4) σ ψ) (hn : 1 ≤ n) {y : M}
    (hy : ∀ J : Finset (Fin (2 * n)), J.card = n → ψ J y = ∏ j : Fin n,
      if (⟨2 * (j : ℕ), by omega⟩ : Fin (2 * n)) ∈ J then
        (if (⟨2 * (j : ℕ) + 1, by omega⟩ : Fin (2 * n)) ∈ J then 0 else -T 4)
      else if (⟨2 * (j : ℕ) + 1, by omega⟩ : Fin (2 * n)) ∈ J then 1 else 0)
    (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation) :
    (-T 2 - T (-2)) * eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) (isUnit_T 2).unit
        (LinkPoly.jones (Braid.platClosure n w) o) =
      C (((-1 : ℤˣ) ^ (Braid.platClosure n w).writhe o : ℤˣ) : ℤ) *
        T (3 * (Braid.platClosure n w).writhe o -
          ((w.map fun x => if x.2 then (1 : ℤ) else -1).sum + 2 * (n : ℤ))) *
        altSum ψ ((w.map fun x => if x.2 then σ x.1 else (σ x.1).symm).prod y) := by
  let A : (LaurentPolynomial ℤ)ˣ := (isUnit_T (-1)).unit
  have hA : ∀ m : ℤ, ((A ^ m : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (-m) := by
    intro m
    have h1 : ∀ j : ℕ, ((A ^ j : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (-(j : ℤ)) := by
      intro j
      rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow, mul_neg_one]
    cases m with
    | ofNat j => simpa using h1 j
    | negSucc j =>
      rw [zpow_negSucc]
      refine Units.inv_eq_of_mul_eq_one_left ?_
      rw [h1, ← T_add]
      simp [Int.negSucc_eq]
  have hinv : ∀ j : ℕ, ((A⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) ^ j = T (j : ℤ) := by
    intro j
    rw [← Units.val_pow_eq_pow_val, inv_pow, ← zpow_natCast, ← zpow_neg, hA, neg_neg]
  have key := mul_jonesAt_eq_zpow_mul_altSum (A := A) (σ := σ) (ψ := ψ)
    (by rw [hinv]; exact h) hn (y := y) (by rw [hinv]; exact hy) w o
  have hx : (isUnit_T (R := ℤ) 2).unit = A⁻¹ ^ 2 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, hinv, IsUnit.unit_spec]
    rfl)
  rw [LinkPoly.jones, hx, map_jonesAt]
  have hu : Units.map (eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) (A⁻¹ ^ 2)).toMonoidHom
      (isUnit_T (R := ℤ) 1).unit = A⁻¹ ^ 2 := Units.ext (by simp)
  erw [hu]
  convert key using 2
  · rw [← Units.val_pow_eq_pow_val A, ← zpow_natCast, hA, hinv]
    norm_num
    ring
  · rw [← neg_one_mul (A ^ 3), mul_zpow, Units.val_mul, ← zpow_natCast A 3, ← zpow_mul, hA, hA,
      mul_assoc, ← T_add]
    congr 1
    · rw [zpow_neg, ← inv_zpow, inv_neg_one]
      have hneg : (-1 : (LaurentPolynomial ℤ)ˣ) =
          Units.map (C : ℤ →+* LaurentPolynomial ℤ).toMonoidHom (-1) := Units.ext (by simp)
      rw [hneg, ← map_zpow]
      rfl
    · congr 1
      ring

end LinkPoly
