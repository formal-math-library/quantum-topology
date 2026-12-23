/-
Rational functions of `z` seen at `z = 0` and at `z = e ^ (θ / 2)`.
-/
import Canon.Lemmas.HomogeneousBraid.Assembly
import Canon.Lemmas.RingTheory.PowerSeries.ExpExpansion
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Linked expansions

A power series `W` in `θ` and a Laurent series `S` in `z` are linked over a Laurent polynomial
`Δ` if they are the expansions, at `z = e ^ (θ / 2)` and at `z = 0`, of one rational function
whose denominator is a power of `Δ`.  The derivative in `θ` goes with the Euler operator
`z / 2 * d / dz`, and a link of zero is zero.

* `HomogeneousBraid.expandAtExp`: the expansion at `z = e ^ (θ / 2)`.
* `HomogeneousBraid.eulerSeries`: the operator `z / 2 * d / dz` on Laurent series.
* `HomogeneousBraid.IsLinked`: the two series come from one rational function.
* `HomogeneousBraid.IsLinked.derivative`, `HomogeneousBraid.IsLinked.eq_zero`.

Lemma-level file: no notion of the library is defined here.
-/

namespace HomogeneousBraid

open PowerSeries

/-- The expansion at `z = e ^ (θ / 2)` of a Laurent polynomial in `z`. -/
noncomputable def expandAtExp : LaurentPolynomial ℚ →+* PowerSeries ℚ :=
  LaurentPolynomial.eval₂ PowerSeries.C (expUnitB (1 / 2))

/-- The expansion of a monomial at `z = e ^ (θ / 2)`. -/
theorem expandAtExp_C_mul_T (a : ℚ) (k : ℤ) :
    expandAtExp (LaurentPolynomial.C a * LaurentPolynomial.T k) =
      PowerSeries.C a * ((expUnitB (k / 2) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  rw [expandAtExp, LaurentPolynomial.eval₂_C_mul_T, expUnit_zpow]
  congr 3
  ring

/-- The expansion of a monomial at `z = 0`. -/
theorem expandAtZero_C_mul_T (a : ℚ) (k : ℤ) :
    expandAtZero (LaurentPolynomial.C a * LaurentPolynomial.T k) = HahnSeries.single k a := by
  rw [map_mul, expandAtZero_T, expandAtZero, LaurentPolynomial.eval₂_C, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add, mul_one]

/-- The coefficients of the expansion at `z = e ^ (θ / 2)`. -/
theorem coeff_expandAtExp (p : LaurentPolynomial ℚ) (n : ℕ) :
    coeff n (expandAtExp p) =
      (p.coeff.sum fun k a => a * ((k : ℚ) / 2) ^ n) / (n.factorial : ℚ) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← add_div]
    congr 1
    symm
    exact Finsupp.sum_add_index' (by simp) (by intros; ring)
  | C_mul_T k a =>
    rw [expandAtExp_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T, PowerSeries.coeff_C_mul,
      coeff_coe_expUnit, ← mul_div_assoc]
    congr 1
    symm
    exact Finsupp.sum_single_index (by simp)

/-- A Laurent polynomial is determined by its expansion at `z = e ^ (θ / 2)`. -/
theorem expandAtExp_injective : Function.Injective expandAtExp := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h : ∀ n : ℕ, ∑ k ∈ p.coeff.support, p.coeff k * ((k : ℚ) / 2) ^ n = 0 := by
    intro n
    have h1 := coeff_expandAtExp p n
    rw [hp, map_zero, eq_comm, div_eq_zero_iff] at h1
    exact h1.resolve_right (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  have hinj : Set.InjOn (fun k : ℤ => (k : ℚ) / 2) (p.coeff.support : Set ℤ) := by
    intro a _ b _ hab
    simpa using hab
  ext k
  by_contra hk
  exact hk (Finset.eq_zero_of_forall_sum_mul_pow_eq_zero p.coeff.support
    (fun k => p.coeff k) (fun k : ℤ => (k : ℚ) / 2) hinj h (Finsupp.mem_support_iff.mpr hk))

/-- A Laurent polynomial is determined by its expansion at `z = 0`. -/
theorem coeff_expandAtZero (p : LaurentPolynomial ℚ) (i : ℤ) :
    (expandAtZero p).coeff i = p.coeff i := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq]
    rfl
  | C_mul_T k a =>
    rw [expandAtZero_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T, HahnSeries.coeff_single]
    change _ = (Finsupp.single k a) i
    rw [Finsupp.single_apply]
    by_cases h : i = k <;> simp [h, eq_comm]

/-- The expansion at `z = 0` is injective. -/
theorem expandAtZero_injective : Function.Injective expandAtZero := by
  intro p q h
  ext i
  rw [← coeff_expandAtZero, ← coeff_expandAtZero, h]

/-- The operator `z / 2 * d / dz` on Laurent series. -/
noncomputable def eulerSeries : LaurentSeries ℚ →ₗ[ℚ] LaurentSeries ℚ where
  toFun S :=
    { coeff := fun i => (i : ℚ) / 2 * S.coeff i
      isPWO_support' := S.isPWO_support.mono fun i hi => by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hi
        exact hi.2 }
  map_add' S T := by
    ext i
    simp [mul_add]
  map_smul' a S := by
    ext i
    simp only [HahnSeries.coeff_smul, RingHom.id_apply, smul_eq_mul]
    ring

/-- The coefficients of `eulerSeries`. -/
@[simp]
theorem coeff_eulerSeries (S : LaurentSeries ℚ) (i : ℤ) :
    (eulerSeries S).coeff i = (i : ℚ) / 2 * S.coeff i :=
  rfl

/-- The derivative of `e ^ (c θ)`. -/
theorem derivative_expUnitB (c : ℚ) :
    derivative ℚ ((expUnitB c : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      PowerSeries.C c * ((expUnitB c : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  ext n
  rw [coeff_derivative, coeff_C_mul, coeff_coe_expUnit, coeff_coe_expUnit, Nat.factorial_succ,
    pow_succ]
  have h : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  push_cast
  field_simp

/-- A Laurent polynomial has a Laurent polynomial as its derivative, the same at both points. -/
theorem exists_derivative (p : LaurentPolynomial ℚ) :
    ∃ q : LaurentPolynomial ℚ, derivative ℚ (expandAtExp p) = expandAtExp q ∧
      ∀ S, eulerSeries (expandAtZero p * S) = expandAtZero q * S + expandAtZero p * eulerSeries S := by
  induction p using LaurentPolynomial.induction_on' with
  | add p p' hp hp' =>
    obtain ⟨q, hq, hqS⟩ := hp
    obtain ⟨q', hq', hqS'⟩ := hp'
    refine ⟨q + q', by simp [hq, hq'], fun S => ?_⟩
    simp only [map_add, add_mul, hqS, hqS']
    abel
  | C_mul_T k a =>
    refine ⟨LaurentPolynomial.C ((k : ℚ) / 2 * a) * LaurentPolynomial.T k, ?_, fun S => ?_⟩
    · rw [expandAtExp_C_mul_T, expandAtExp_C_mul_T, Derivation.leibniz, derivative_C,
        derivative_expUnitB, smul_eq_mul, smul_eq_mul, map_mul, mul_zero, add_zero]
      ring
    · simp only [expandAtZero_C_mul_T]
      ext i
      simp only [coeff_eulerSeries, HahnSeries.coeff_add, HahnSeries.coeff_single_mul]
      push_cast
      ring

/-- The series `W` in `θ` and `S` in `z` are the expansions at `z = e ^ (θ / 2)` and at `z = 0`
of one rational function with a power of `Δ` as denominator. -/
def IsLinked (Δ : LaurentPolynomial ℚ) (W : PowerSeries ℚ) (S : LaurentSeries ℚ) : Prop :=
  ∃ (N : LaurentPolynomial ℚ) (e : ℕ),
    W * expandAtExp Δ ^ e = expandAtExp N ∧ S * expandAtZero Δ ^ e = expandAtZero N

variable {Δ : LaurentPolynomial ℚ} {W W' : PowerSeries ℚ} {S S' : LaurentSeries ℚ}

/-- Zero is linked to zero. -/
theorem isLinked_zero : IsLinked Δ 0 0 := ⟨0, 0, by simp, by simp⟩

/-- Sums of linked series are linked. -/
theorem IsLinked.add (h : IsLinked Δ W S) (h' : IsLinked Δ W' S') :
    IsLinked Δ (W + W') (S + S') := by
  obtain ⟨N, e, h1, h2⟩ := h
  obtain ⟨N', e', h1', h2'⟩ := h'
  refine ⟨N * Δ ^ e' + N' * Δ ^ e, e + e', ?_, ?_⟩ <;>
    simp only [map_add, map_mul, map_pow, pow_add, ← h1, ← h1', ← h2, ← h2'] <;> ring

/-- Finite sums of linked series are linked. -/
theorem isLinked_sum {α : Type*} (s : Finset α) {W : α → PowerSeries ℚ}
    {S : α → LaurentSeries ℚ} (h : ∀ a ∈ s, IsLinked Δ (W a) (S a)) :
    IsLinked Δ (∑ a ∈ s, W a) (∑ a ∈ s, S a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLinked_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- Linked series times a Laurent polynomial are linked. -/
theorem IsLinked.mul_left (h : IsLinked Δ W S) (p : LaurentPolynomial ℚ) :
    IsLinked Δ (expandAtExp p * W) (expandAtZero p * S) := by
  obtain ⟨N, e, h1, h2⟩ := h
  exact ⟨p * N, e, by rw [map_mul, mul_assoc, h1], by rw [map_mul, mul_assoc, h2]⟩

/-- Linked series times a rational number are linked. -/
theorem IsLinked.const_mul (h : IsLinked Δ W S) (a : ℚ) :
    IsLinked Δ (PowerSeries.C a * W) (HahnSeries.C a * S) := by
  have h1 := h.mul_left (LaurentPolynomial.C a)
  rwa [expandAtExp, expandAtZero, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_C] at h1

/-- The derivative of a linked series is linked to its Euler derivative. -/
theorem IsLinked.derivative (h : IsLinked Δ W S) :
    IsLinked Δ (PowerSeries.derivative ℚ W) (eulerSeries S) := by
  obtain ⟨N, e, h1, h2⟩ := h
  obtain ⟨a, ha, haS⟩ := exists_derivative (Δ ^ e)
  obtain ⟨b, hb, hbS⟩ := exists_derivative N
  rw [map_pow] at ha
  have h3 := congrArg (PowerSeries.derivative ℚ) h1
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha, hb] at h3
  have h4 : eulerSeries (expandAtZero (Δ ^ e) * S) = eulerSeries (expandAtZero N) := by
    rw [map_pow, mul_comm, h2]
  have h5 := hbS 1
  have h1e : eulerSeries (1 : LaurentSeries ℚ) = 0 := by
    ext i
    rw [coeff_eulerSeries, HahnSeries.coeff_one]
    by_cases hi : i = 0 <;> simp [hi]
  rw [mul_one, mul_one, h1e, mul_zero, add_zero] at h5
  rw [haS, h5, map_pow] at h4
  refine ⟨b * Δ ^ e - N * a, e + e, ?_, ?_⟩
  · rw [map_sub, map_mul, map_mul, map_pow, pow_add, ← h3, ← h1]
    ring
  · rw [map_sub, map_mul, map_mul, map_pow, pow_add, ← h4, ← h2]
    ring

/-- Iterated derivatives of linked series are linked. -/
theorem IsLinked.derivative_iterate (h : IsLinked Δ W S) (p : ℕ) :
    IsLinked Δ ((PowerSeries.derivative ℚ)^[p] W) (eulerSeries^[p] S) := by
  induction p with
  | zero => exact h
  | succ p ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.derivative

/-- The coefficients of an iterated Euler derivative. -/
theorem coeff_eulerSeries_iterate (S : LaurentSeries ℚ) (p : ℕ) (i : ℤ) :
    (eulerSeries^[p] S).coeff i = ((i : ℚ) / 2) ^ p * S.coeff i := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply', coeff_eulerSeries, ih, pow_succ]
    ring

/-- A Laurent series linked to zero is zero. -/
theorem IsLinked.eq_zero (hΔ : Δ ≠ 0) (h : IsLinked Δ 0 S) : S = 0 := by
  obtain ⟨N, e, h1, h2⟩ := h
  rw [zero_mul, eq_comm, map_eq_zero_iff _ expandAtExp_injective] at h1
  rw [h1, map_zero] at h2
  exact (mul_eq_zero.mp h2).resolve_right
    (pow_ne_zero _ ((map_ne_zero_iff _ expandAtZero_injective).mpr hΔ))

end HomogeneousBraid
