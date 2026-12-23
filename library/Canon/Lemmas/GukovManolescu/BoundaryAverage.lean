import Canon.GukovManolescu.Expansion
import Canon.Lemmas.Checks.Plumbing.LaurentExpansion

/-!
# The boundary values as averages of two expansions

The boundary values of a Gukov–Manolescu series are the symmetric expansions of the rational
functions `(x^{1/2} - x^{-1/2}) P_r(x) Δ(x)^{-(2r+1)}`: the average of the series in powers of
`s = x^{1/2}` that converges for `x → 0` and of the one that converges for `x → ∞`.

## Main results

* `GukovManolescu.boundaryCoeff_eq_average`
-/

open LaurentPolynomial
open scoped LaurentPolynomial

namespace GukovManolescu

open Checks.LaurentExpansion

/-- The value at `s` of a polynomial in which `T²` is put for `T`, the value at `s²`. -/
theorem eval₂_eval₂_two {R : Type*} [CommRing R] (i : R →+* ℚ[T;T⁻¹]) (s : ℂˣ) (p : R[T;T⁻¹]) :
    eval₂ (algebraMap ℚ ℂ) s (eval₂ i (isUnit_T 2).unit p) =
      eval₂ ((eval₂ (algebraMap ℚ ℂ) s).comp i) (s ^ 2) p := by
  have hu : Units.map (eval₂ (algebraMap ℚ ℂ) s : ℚ[T;T⁻¹] →* ℂ) (isUnit_T 2).unit = s ^ 2 :=
    Units.ext (eval₂_T (algebraMap ℚ ℂ) s 2)
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [eval₂_C_mul_T, eval₂_C_mul_T, map_mul, RingHom.comp_apply, ← hu, ← map_zpow]
    rfl

theorem unit_T_two_zpow (m : ℤ) :
    (((isUnit_T 2 : IsUnit (T 2 : ℚ[T;T⁻¹])).unit ^ m : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) = T (2 * m) := by
  have h : (isUnit_T 2 : IsUnit (T 2 : ℚ[T;T⁻¹])).unit =
      ⟨T 2, T (-2), by rw [← T_add, add_neg_cancel, T_zero], by
        rw [← T_add, neg_add_cancel, T_zero]⟩ := Units.ext rfl
  rw [h]
  induction m with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, ← T_add, mul_add, mul_one]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, Units.inv_mk, ← T_add, mul_sub, mul_one, sub_eq_add_neg]

/-- **The boundary values are the symmetric expansion** of the functions
`(s - s⁻¹) P_r(s²) Δ(s²)^{-(2r+1)}` of `s = x^{1/2}`, the average of their expansions as `x → 0`
and as `x → ∞`. -/
theorem boundaryCoeff_eq_average {Δ : ℤ[T;T⁻¹]} (hΔ : Δ ≠ 0) (P : ℕ → ℚ[T;T⁻¹]) (r : ℕ)
    {f : ℂˣ → ℂ} (hf : ∀ s : ℂˣ, f s = ((s : ℂ) - (s : ℂ)⁻¹) *
      eval₂ (algebraMap ℚ ℂ) (s ^ 2) (P r) / eval₂ (algebraMap ℤ ℂ) (s ^ 2) Δ ^ (2 * r + 1))
    {c d : ℤ → ℂ} (hc : IsExpansionAtZero f c) (hd : IsExpansionAtInfinity f d) (k : ℤ) :
    (boundaryCoeff Δ P r k : ℂ) = (c k + d k) / 2 := by
  set a : ℚ[T;T⁻¹] := (T 1 - T (-1)) * eval₂ C (isUnit_T 2).unit (P r)
  set b : ℚ[T;T⁻¹] := eval₂ ((C : ℚ →+* ℚ[T;T⁻¹]).comp (Int.castRingHom ℚ)) (isUnit_T 2).unit Δ
    with hb'
  have hfr : f = ratio a (b ^ (2 * r + 1)) := by
    funext s
    rw [hf, ratio, map_pow, map_mul, map_sub, eval₂_T, eval₂_T, eval₂_eval₂_two, eval₂_eval₂_two]
    have h₁ : (eval₂ (algebraMap ℚ ℂ) s).comp (C : ℚ →+* ℚ[T;T⁻¹]) = algebraMap ℚ ℂ :=
      RingHom.ext fun x => eval₂_C _ s x
    rw [← RingHom.comp_assoc, h₁, RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ))
      (algebraMap ℤ ℂ)]
    simp
  have hb : b ≠ 0 := by
    have key (n : ℤ) : b.coeff (2 * n) = Δ.coeff n := by
      rw [hb']
      clear hfr hb' hf hc hd hΔ
      induction Δ using LaurentPolynomial.induction_on' with
      | add p q hp hq => simp [hp, hq]
      | C_mul_T m a =>
        rw [eval₂_C_mul_T, unit_T_two_zpow, RingHom.comp_apply, ← single_eq_C_mul_T,
          ← single_eq_C_mul_T]
        simp [-single_eq_C_mul_T, Finsupp.single_apply]
    intro h
    refine hΔ (AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_))
    simpa [h] using (key n).symm
  subst hfr
  exact balancedExpansion_eq_average (pow_ne_zero _ hb) hc hd k

end GukovManolescu
