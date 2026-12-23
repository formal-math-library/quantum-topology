import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Polynomials in `T - T⁻¹` and in `T + T⁻¹ - 2` inside the integral Laurent polynomials

The Conway variable is `z = x^{1/2} - x^{-1/2}`; with `T = x^{1/2}` it is the element `T - T⁻¹`
of `ℤ[T;T⁻¹]`. Its square, in the variable `x`, is `x + x⁻¹ - 2`. A Laurent polynomial that is
symmetric under the inversion of the variable is a polynomial in either of them.

## Main results

* `LaurentPolynomial.aeval_T_sub_T_neg_injective`: a polynomial with integer coefficients is
  determined by its value at `T - T⁻¹`.
* `LaurentPolynomial.exists_aeval_eq_T_add_T_neg`: `T^{2n} + T^{-2n}` is a polynomial in
  `T - T⁻¹`.
* `LaurentPolynomial.induction_on_of_invert_eq`: induction for symmetric Laurent polynomials.
* `LaurentPolynomial.exists_aeval_eq_mapDomain_of_invert_eq`: if `Δ` is symmetric under
  `T ↦ T⁻¹`, then `Δ(T²)` is a polynomial in `T - T⁻¹`.
* `LaurentPolynomial.exists_aeval_eq_neg_T_mul_mapDomain_of_invert_eq`: if
  `Δ(T⁻¹) = -T Δ(T)`, then `-T Δ(T²)` is a polynomial in `T - T⁻¹`.
* `LaurentPolynomial.aeval_T_add_T_neg_sub_two_injective`: a polynomial with integer
  coefficients is determined by its value at `T + T⁻¹ - 2`.
* `LaurentPolynomial.exists_aeval_T_add_T_neg_sub_two_eq_of_invert_eq`: if `Δ` is symmetric
  under `T ↦ T⁻¹`, then `Δ` is a polynomial in `T + T⁻¹ - 2`.
* `LaurentPolynomial.invert_aeval_T_add_T_neg_sub_two`: conversely, a polynomial in
  `T + T⁻¹ - 2` is symmetric under `T ↦ T⁻¹`.
-/

open scoped LaurentPolynomial
open Polynomial (aeval)

namespace LaurentPolynomial

/-- The value at the rational unit `u` of a polynomial in `T - T⁻¹` is the value of the
polynomial at `u - u⁻¹`. -/
theorem eval₂_aeval_T_sub_T_neg (u : ℚˣ) (P : Polynomial ℤ) :
    eval₂ (Int.castRingHom ℚ) u (aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) P) =
      (P.map (Int.castRingHom ℚ)).eval ((u : ℚ) - (u : ℚ)⁻¹) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval_map]
  congr 1
  · exact RingHom.ext_int _ _
  · rw [map_sub, eval₂_T, eval₂_T]
    simp

/-- A polynomial with integer coefficients is determined by its value at `T - T⁻¹`: the
element `T - T⁻¹` of `ℤ[T;T⁻¹]` is transcendental over `ℤ`. -/
theorem aeval_T_sub_T_neg_injective :
    Function.Injective (aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) : Polynomial ℤ → ℤ[T;T⁻¹]) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  have hroot : ∀ n : ℕ,
      (P.map (Int.castRingHom ℚ)).IsRoot (((n : ℚ) + 2) - ((n : ℚ) + 2)⁻¹) := by
    intro n
    have hn : ((n : ℚ) + 2) ≠ 0 := by positivity
    have := eval₂_aeval_T_sub_T_neg (Units.mk0 _ hn) P
    rw [hP, map_zero] at this
    exact this.symm
  have hinj : Function.Injective fun n : ℕ => ((n : ℚ) + 2) - ((n : ℚ) + 2)⁻¹ := by
    intro a b hab
    simp only at hab
    have ha : ((a : ℚ) + 2) ≠ 0 := by positivity
    have hb : ((b : ℚ) + 2) ≠ 0 := by positivity
    have hpos : (0 : ℚ) < 1 + ((a : ℚ) + 2)⁻¹ * ((b : ℚ) + 2)⁻¹ := by positivity
    have h2 : (((a : ℚ) + 2) - ((b : ℚ) + 2)) * (1 + ((a : ℚ) + 2)⁻¹ * ((b : ℚ) + 2)⁻¹) = 0 := by
      field_simp
      field_simp at hab
      linear_combination hab
    rcases mul_eq_zero.mp h2 with h | h
    · exact_mod_cast (by linarith : (a : ℚ) = b)
    · exact absurd h hpos.ne'
  have h0 : P.map (Int.castRingHom ℚ) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _
      (Set.infinite_of_injective_forall_mem hinj hroot)
  exact (Polynomial.map_eq_zero_iff (RingHom.injective_int _)).mp h0

/-- `T^{2n} + T^{-2n}` is a polynomial with integer coefficients in `T - T⁻¹`. -/
theorem exists_aeval_eq_T_add_T_neg (n : ℕ) :
    ∃ P : Polynomial ℤ,
      aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) P = T (2 * (n : ℤ)) + T (-(2 * (n : ℤ))) := by
  have h2 : aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) (2 : Polynomial ℤ) = 2 := map_ofNat _ 2
  have hsq : aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) (Polynomial.X ^ 2 + 2 : Polynomial ℤ) =
      T 2 + T (-2) := by
    have h1 : (T 1 * T (-1) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; exact T_zero
    have h3 : (T 1 * T 1 : ℤ[T;T⁻¹]) = T 2 := by rw [← T_add]; rfl
    have h4 : (T (-1) * T (-1) : ℤ[T;T⁻¹]) = T (-2) := by rw [← T_add]; rfl
    rw [map_add, map_pow, Polynomial.aeval_X, h2]
    linear_combination h3 + h4 - 2 * h1
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨2, by rw [h2]; simp [T_zero, one_add_one_eq_two]⟩
  | one => exact ⟨Polynomial.X ^ 2 + 2, by simpa using hsq⟩
  | more n h0 h1 =>
    obtain ⟨P0, hP0⟩ := h0
    obtain ⟨P1, hP1⟩ := h1
    refine ⟨(Polynomial.X ^ 2 + 2) * P1 - P0, ?_⟩
    rw [map_sub, map_mul, hP0, hP1, hsq]
    push_cast
    simp only [add_mul, mul_add, ← T_add]
    ring_nf

/-- Doubling the exponents of the monomial `a Tⁿ` gives `a T^{2n}`. -/
theorem mapDomain_two_mul_C_mul_T (a n : ℤ) :
    AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (C a * T n : ℤ[T;T⁻¹]) =
      C a * T (2 * n) := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T]
  exact AddMonoidAlgebra.mapDomain_single

/-- The coefficients of the monomial `a Tⁿ`. -/
theorem coeff_C_mul_T_apply (a n k : ℤ) :
    (C a * T n : ℤ[T;T⁻¹]).coeff k = if n = k then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Induction for symmetric Laurent polynomials: a property that holds for the constants and
for the multiples of `Tⁿ + T⁻ⁿ`, `n ≥ 1`, and that is preserved by sums, holds for every
Laurent polynomial with integer coefficients that is symmetric under `T ↦ T⁻¹`. -/
theorem induction_on_of_invert_eq {p : ℤ[T;T⁻¹] → Prop} (hC : ∀ a : ℤ, p (C a))
    (hT : ∀ (a : ℤ) (n : ℕ), p (C a * (T ((n : ℤ) + 1) + T (-((n : ℤ) + 1)))))
    (hadd : ∀ x y : ℤ[T;T⁻¹], p x → p y → p (x + y)) {Δ : ℤ[T;T⁻¹]} (h : invert Δ = Δ) :
    p Δ := by
  suffices H : ∀ N : ℕ, ∀ Δ : ℤ[T;T⁻¹], invert Δ = Δ →
      (∀ k : ℤ, (N : ℤ) < |k| → Δ.coeff k = 0) → p Δ by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k : ℤ, (N : ℤ) < |k| → Δ.coeff k = 0 := by
      refine ⟨Δ.coeff.support.sup Int.natAbs, fun k hk => ?_⟩
      by_contra hne
      have hmem : k ∈ Δ.coeff.support := Finsupp.mem_support_iff.mpr hne
      have hle : ((k.natAbs : ℕ) : ℤ) ≤ ((Δ.coeff.support.sup Int.natAbs : ℕ) : ℤ) := by
        exact_mod_cast Finset.le_sup (f := Int.natAbs) hmem
      rw [Int.natCast_natAbs] at hle
      exact absurd hk (not_lt.mpr hle)
    exact H N Δ h hN
  intro N
  induction N with
  | zero =>
    intro Δ _ h0
    have hΔ : Δ = C (Δ.coeff 0) := by
      ext k
      rw [← mul_one (C (Δ.coeff 0)), ← T_zero, coeff_C_mul_T_apply]
      split_ifs with hk
      · rw [hk]
      · exact h0 k (by simpa using abs_pos.mpr (Ne.symm hk))
    rw [hΔ]
    exact hC _
  | succ N ih =>
    intro Δ hsym hN
    set a := Δ.coeff ((N : ℤ) + 1) with ha
    have hsymk : ∀ k : ℤ, Δ.coeff (-k) = Δ.coeff k := fun k => by
      rw [← invert_apply, hsym]
    set Δ' : ℤ[T;T⁻¹] := Δ - (C a * T ((N : ℤ) + 1) + C a * T (-((N : ℤ) + 1))) with hΔ'
    have hsym' : invert Δ' = Δ' := by
      rw [hΔ', map_sub, map_add, map_mul, map_mul, invert_C, invert_T, invert_T, hsym, neg_neg,
        add_comm]
    have hN' : ∀ k : ℤ, (N : ℤ) < |k| → Δ'.coeff k = 0 := by
      intro k hk
      rw [hΔ', AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add]
      simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        coeff_C_mul_T_apply]
      by_cases h1 : (N : ℤ) + 1 = k
      · have h2 : ¬ (-((N : ℤ) + 1) = k) := by omega
        rw [if_pos h1, if_neg h2, ← h1, ← ha]
        ring
      · by_cases h2 : -((N : ℤ) + 1) = k
        · rw [if_neg h1, if_pos h2, ← h2, hsymk, ← ha]
          ring
        · rw [if_neg h1, if_neg h2, add_zero, sub_zero]
          apply hN
          push_cast
          rcases abs_cases k with ⟨hk1, _⟩ | ⟨hk1, _⟩ <;> omega
    have hΔ : Δ = Δ' + C a * (T ((N : ℤ) + 1) + T (-((N : ℤ) + 1))) := by
      rw [hΔ', mul_add, sub_add_cancel]
    rw [hΔ]
    exact hadd _ _ (ih Δ' hsym' hN') (hT a N)

/-- A Laurent polynomial `Δ` with integer coefficients that is symmetric under `T ↦ T⁻¹`
becomes, after doubling all exponents, a polynomial in `T - T⁻¹`: there is `P` with
`P(T - T⁻¹) = Δ(T²)`. -/
theorem exists_aeval_eq_mapDomain_of_invert_eq {Δ : ℤ[T;T⁻¹]} (h : invert Δ = Δ) :
    ∃ P : Polynomial ℤ,
      aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) P =
        AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ := by
  refine induction_on_of_invert_eq
    (p := fun Δ => ∃ P : Polynomial ℤ, aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) P =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ)
    (fun a => ⟨Polynomial.C a, ?_⟩) (fun a n => ?_) (fun x y hx hy => ?_) h
  · have h0 := mapDomain_two_mul_C_mul_T a 0
    rw [mul_zero, T_zero, mul_one] at h0
    rw [Polynomial.aeval_C, h0]
    rfl
  · obtain ⟨Q, hQ⟩ := exists_aeval_eq_T_add_T_neg (n + 1)
    refine ⟨Polynomial.C a * Q, ?_⟩
    rw [map_mul, hQ, Polynomial.aeval_C, mul_add (C a) (T _), AddMonoidAlgebra.mapDomain_add,
      mapDomain_two_mul_C_mul_T, mapDomain_two_mul_C_mul_T]
    push_cast
    rw [mul_add, mul_neg]
    rfl
  · obtain ⟨P, hP⟩ := hx
    obtain ⟨P', hP'⟩ := hy
    exact ⟨P + P', by rw [map_add, hP, hP', AddMonoidAlgebra.mapDomain_add]⟩

/-- A Laurent polynomial `Δ` with integer coefficients and `Δ(T⁻¹) = -T Δ(T)` becomes, after
doubling all exponents and multiplying by `-T`, a polynomial in `T - T⁻¹`: there is `P` with
`P(T - T⁻¹) = -T Δ(T²)`. -/
theorem exists_aeval_eq_neg_T_mul_mapDomain_of_invert_eq {Δ : ℤ[T;T⁻¹]}
    (h : invert Δ = -(T 1 * Δ)) :
    ∃ P : Polynomial ℤ,
      aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) P =
        -T 1 * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ := by
  have h1 : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; exact T_zero
  have hE : invert ((1 - T 1) * Δ) = (1 - T 1) * Δ := by
    rw [map_mul, map_sub, map_one, invert_T, h]
    linear_combination Δ * h1
  obtain ⟨P, hP⟩ := exists_aeval_eq_mapDomain_of_invert_eq hE
  have hmul : AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) ((1 - T 1) * Δ) =
      (1 - T 2) * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ := by
    have h2 := (AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ))).map_mul
      ((1 - T 1 : ℤ[T;T⁻¹])) Δ
    have h3 : AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ))
        (1 - T 1 : ℤ[T;T⁻¹]) = 1 - T 2 := by
      rw [map_sub, map_one]
      congr 1
      exact AddMonoidAlgebra.mapDomain_single
    rw [h3] at h2
    exact h2
  rw [hmul] at hP
  -- the constant coefficient of `P` vanishes: evaluate at `T = 1`
  have h0 : P.coeff 0 = 0 := by
    have h4 := congrArg (eval₂ (RingHom.id ℤ) 1) hP
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_mul, map_sub, map_sub, eval₂_T, eval₂_T,
      eval₂_T, map_one] at h4
    simpa [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval₂_at_zero] using h4
  obtain ⟨Q, rfl⟩ : Polynomial.X ∣ P := Polynomial.X_dvd_iff.mpr h0
  refine ⟨Q, ?_⟩
  have hz : (T 1 - T (-1) : ℤ[T;T⁻¹]) ≠ 0 := by
    intro hz
    have h5 : aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) (Polynomial.X : Polynomial ℤ) =
        aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) (0 : Polynomial ℤ) := by
      rw [Polynomial.aeval_X, map_zero, hz]
    exact Polynomial.X_ne_zero (aeval_T_sub_T_neg_injective h5)
  have h6 : (T 1 : ℤ[T;T⁻¹]) * T 1 = T 2 := by rw [← T_add]; rfl
  rw [map_mul, Polynomial.aeval_X] at hP
  apply mul_left_cancel₀ hz
  rw [hP]
  linear_combination AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ * h6 -
    AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ * h1

/-! ### Polynomials in `T + T⁻¹ - 2` -/

/-- The value at the rational unit `u` of a polynomial in `T + T⁻¹ - 2` is the value of the
polynomial at `u + u⁻¹ - 2`. -/
theorem eval₂_aeval_T_add_T_neg_sub_two (u : ℚˣ) (P : Polynomial ℤ) :
    eval₂ (Int.castRingHom ℚ) u (aeval (T 1 + T (-1) - 2 : ℤ[T;T⁻¹]) P) =
      (P.map (Int.castRingHom ℚ)).eval ((u : ℚ) + (u : ℚ)⁻¹ - 2) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval_map]
  congr 1
  · exact RingHom.ext_int _ _
  · rw [map_sub, map_add, eval₂_T, eval₂_T, map_ofNat]
    simp

/-- A polynomial with integer coefficients is determined by its value at `T + T⁻¹ - 2`: the
element `T + T⁻¹ - 2` of `ℤ[T;T⁻¹]` is transcendental over `ℤ`. -/
theorem aeval_T_add_T_neg_sub_two_injective :
    Function.Injective
      (aeval (T 1 + T (-1) - 2 : ℤ[T;T⁻¹]) : Polynomial ℤ → ℤ[T;T⁻¹]) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  have hroot : ∀ n : ℕ,
      (P.map (Int.castRingHom ℚ)).IsRoot (((n : ℚ) + 2) + ((n : ℚ) + 2)⁻¹ - 2) := by
    intro n
    have hn : ((n : ℚ) + 2) ≠ 0 := by positivity
    have := eval₂_aeval_T_add_T_neg_sub_two (Units.mk0 _ hn) P
    rw [hP, map_zero] at this
    exact this.symm
  have hinj : Function.Injective fun n : ℕ => ((n : ℚ) + 2) + ((n : ℚ) + 2)⁻¹ - 2 := by
    intro a b hab
    simp only at hab
    have ha : ((a : ℚ) + 2) ≠ 0 := by positivity
    have hb : ((b : ℚ) + 2) ≠ 0 := by positivity
    have hle : ∀ c : ℕ, ((c : ℚ) + 2)⁻¹ ≤ 2⁻¹ := fun c =>
      inv_anti₀ (by norm_num) (by linarith [c.cast_nonneg (α := ℚ)])
    have ha2 := hle a
    have hb2 := hle b
    have ha0 : (0 : ℚ) ≤ ((a : ℚ) + 2)⁻¹ := by positivity
    have hb0 : (0 : ℚ) ≤ ((b : ℚ) + 2)⁻¹ := by positivity
    have hpos : (0 : ℚ) < 1 - ((a : ℚ) + 2)⁻¹ * ((b : ℚ) + 2)⁻¹ := by nlinarith
    have h2 : (((a : ℚ) + 2) - ((b : ℚ) + 2)) * (1 - ((a : ℚ) + 2)⁻¹ * ((b : ℚ) + 2)⁻¹) = 0 := by
      field_simp
      field_simp at hab
      linear_combination hab
    rcases mul_eq_zero.mp h2 with h | h
    · exact_mod_cast (by linarith : (a : ℚ) = b)
    · exact absurd h hpos.ne'
  have h0 : P.map (Int.castRingHom ℚ) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _
      (Set.infinite_of_injective_forall_mem hinj hroot)
  exact (Polynomial.map_eq_zero_iff (RingHom.injective_int _)).mp h0

/-- `Tⁿ + T⁻ⁿ` is a polynomial with integer coefficients in `T + T⁻¹ - 2`. -/
theorem exists_aeval_T_add_T_neg_sub_two_eq (n : ℕ) :
    ∃ P : Polynomial ℤ,
      aeval (T 1 + T (-1) - 2 : ℤ[T;T⁻¹]) P = T (n : ℤ) + T (-(n : ℤ)) := by
  have h2 : aeval (T 1 + T (-1) - 2 : ℤ[T;T⁻¹]) (2 : Polynomial ℤ) = 2 := map_ofNat _ 2
  have hX : aeval (T 1 + T (-1) - 2 : ℤ[T;T⁻¹]) (Polynomial.X + 2 : Polynomial ℤ) =
      T 1 + T (-1) := by
    rw [map_add, Polynomial.aeval_X, h2, sub_add_cancel]
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨2, by rw [h2]; simp [T_zero, one_add_one_eq_two]⟩
  | one => exact ⟨Polynomial.X + 2, by simpa using hX⟩
  | more n h0 h1 =>
    obtain ⟨P0, hP0⟩ := h0
    obtain ⟨P1, hP1⟩ := h1
    refine ⟨(Polynomial.X + 2) * P1 - P0, ?_⟩
    rw [map_sub, map_mul, hP0, hP1, hX]
    push_cast
    simp only [add_mul, mul_add, ← T_add]
    ring_nf

/-- A Laurent polynomial with integer coefficients that is symmetric under `T ↦ T⁻¹` is a
polynomial with integer coefficients in `T + T⁻¹ - 2`. -/
theorem exists_aeval_T_add_T_neg_sub_two_eq_of_invert_eq {Δ : ℤ[T;T⁻¹]} (h : invert Δ = Δ) :
    ∃ d : Polynomial ℤ, aeval (T 1 + T (-1) - 2 : ℤ[T;T⁻¹]) d = Δ := by
  refine induction_on_of_invert_eq
    (p := fun Δ => ∃ d : Polynomial ℤ, aeval (T 1 + T (-1) - 2 : ℤ[T;T⁻¹]) d = Δ)
    (fun a => ⟨Polynomial.C a, ?_⟩) (fun a n => ?_) (fun x y hx hy => ?_) h
  · rw [Polynomial.aeval_C]
    rfl
  · obtain ⟨Q, hQ⟩ := exists_aeval_T_add_T_neg_sub_two_eq (n + 1)
    refine ⟨Polynomial.C a * Q, ?_⟩
    rw [map_mul, hQ, Polynomial.aeval_C]
    push_cast
    rfl
  · obtain ⟨P, hP⟩ := hx
    obtain ⟨P', hP'⟩ := hy
    exact ⟨P + P', by rw [map_add, hP, hP']⟩

/-- The value of a polynomial at `T + T⁻¹ - 2` is symmetric under `T ↦ T⁻¹`. -/
theorem invert_aeval_T_add_T_neg_sub_two (P : Polynomial ℤ) :
    invert (aeval (T 1 + T (-1) - 2 : ℤ[T;T⁻¹]) P) = aeval (T 1 + T (-1) - 2 : ℤ[T;T⁻¹]) P := by
  have h : invert (T 1 + T (-1) - 2 : ℤ[T;T⁻¹]) = T 1 + T (-1) - 2 := by
    rw [map_sub, map_add, invert_T, invert_T, neg_neg, add_comm]
    congr 1
    exact map_ofNat _ 2
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, map_mul, map_pow, h]
    congr 1
    simp

end LaurentPolynomial
