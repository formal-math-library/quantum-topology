import Canon.Lemmas.DerivedGeometry.DeRhamLine.Thickening
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-!
# The derivative on the thickenings of a point of the line

On `A[e]/e^(m+1)` the derivative in `e` takes values in `A[e]/e^m`, is split surjective in
characteristic zero with the constants as kernel, and commutes with the maps that move the centre.

## Main definitions

* `LanglandsSpectral.Thickening.derivative`,
  `LanglandsSpectral.Thickening.antiderivative`.

## Main results

* `LanglandsSpectral.Thickening.algebraMap_coeff_add_antiderivative`: the splitting.
* `LanglandsSpectral.Thickening.derivative_map`: changes of centre.
-/

noncomputable section

open Polynomial DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.Thickening

namespace LanglandsSpectral.Thickening

universe u v

section

variable {k : Type u} [CommRing k] {A : Type v} [CommRing A] [Algebra k[X] A] {m : ℕ}

/-- Linear maps out of a thickening agree when they agree on the powers of `e`. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module A M]
    {f g : Thickening k A m →ₗ[A] M} (h : ∀ i < m, f (eps k A m ^ i) = g (eps k A m ^ i)) :
    f = g :=
  LinearMap.ext fun x => by
    rw [← sum_coeff x, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i hi => by
      rw [← Algebra.smul_def, map_smul, map_smul, h i (Finset.mem_range.1 hi)]

variable (k A m) in
/-- The derivative `e^i ↦ i e^(i-1)`. -/
def derivative : Thickening k A (m + 1) →ₗ[A] Thickening k A m :=
  ∑ i ∈ Finset.range m, (coeff k A (m + 1) (i + 1)).smulRight ((i + 1) • eps k A m ^ i)

/-- The derivative of a power of `e`. -/
theorem derivative_eps_pow (j : ℕ) :
    derivative k A m (eps k A (m + 1) ^ j) = j • eps k A m ^ (j - 1) := by
  rw [derivative, LinearMap.sum_apply]
  have h : ∀ i ∈ Finset.range m, ((coeff k A (m + 1) (i + 1)).smulRight
      ((i + 1) • eps k A m ^ i)) (eps k A (m + 1) ^ j) =
        if i + 1 = j then (i + 1) • eps k A m ^ i else 0 := fun i hi => by
    rw [LinearMap.smulRight_apply, coeff_eps_pow (Nat.succ_lt_succ (Finset.mem_range.1 hi))]
    split_ifs
    · exact one_smul A _
    · exact zero_smul A _
  rw [Finset.sum_congr rfl h]
  rcases j with _ | j
  · simp
  · simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq', Nat.add_sub_cancel]
    split_ifs with hj
    · rfl
    · rw [pow_eq_zero_of_le (not_lt.1 fun h => hj (Finset.mem_range.2 h)) eps_pow, smul_zero]

/-- The derivative of a multiple of a power of `e`. -/
theorem derivative_algebraMap_mul_eps_pow (a : A) (j : ℕ) :
    derivative k A m (algebraMap A _ a * eps k A (m + 1) ^ j) =
      algebraMap A _ a * (j • eps k A m ^ (j - 1)) := by
  rw [← Algebra.smul_def, map_smul, derivative_eps_pow, Algebra.smul_def]

/-- Constants have derivative zero. -/
theorem derivative_algebraMap (a : A) : derivative k A m (algebraMap A _ a) = 0 := by
  simpa using derivative_algebraMap_mul_eps_pow (k := k) (m := m) a 0

/-- The product rule with a translate of `e`. -/
theorem derivative_mul_eps_add (y : Thickening k A (m + 1)) (c : A) :
    derivative k A m (y * (eps k A (m + 1) + algebraMap A _ c)) =
      derivative k A m y * (eps k A m + algebraMap A _ c) + proj k A m.le_succ y := by
  rw [← sum_coeff y, Finset.sum_mul, map_sum, map_sum, map_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  set a := coeff k A (m + 1) i y
  rw [mul_add, map_add, mul_assoc, ← pow_succ, derivative_algebraMap_mul_eps_pow,
    mul_right_comm, ← map_mul, derivative_algebraMap_mul_eps_pow,
    derivative_algebraMap_mul_eps_pow, map_mul, map_mul, map_pow, proj_eps, AlgHom.commutes]
  rcases i with _ | i
  · simp
  · simp only [Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

/-- The derivative of a power of a translate of `e`. -/
theorem derivative_eps_add_pow (c : A) (j : ℕ) :
    derivative k A m ((eps k A (m + 1) + algebraMap A _ c) ^ j) =
      j • (eps k A m + algebraMap A _ c) ^ (j - 1) := by
  induction j with
  | zero => simpa using derivative_algebraMap (k := k) (m := m) (1 : A)
  | succ j ih =>
    rw [pow_succ, derivative_mul_eps_add, ih, map_pow, map_add, proj_eps, AlgHom.commutes]
    rcases j with _ | j
    · simp
    · simp only [Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

/-- **The derivative commutes with changes of centre.** -/
theorem derivative_map {B : Type v} [CommRing B] [Algebra k[X] B] {q : ℕ} (h : A →+* B) (c : B)
    (g' : Thickening k A (m + 1) →+* Thickening k B (q + 1))
    (g : Thickening k A m →+* Thickening k B q)
    (hg' : ∀ a, g' (algebraMap A _ a) = algebraMap B _ (h a))
    (hg : ∀ a, g (algebraMap A _ a) = algebraMap B _ (h a))
    (he' : g' (eps k A (m + 1)) = eps k B (q + 1) + algebraMap B _ c)
    (he : g (eps k A m) = eps k B q + algebraMap B _ c) (x : Thickening k A (m + 1)) :
    derivative k B q (g' x) = g (derivative k A m x) := by
  rw [← sum_coeff x]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_algebraMap_mul_eps_pow, map_mul, map_pow, hg', he', ← Algebra.smul_def, map_smul,
    derivative_eps_add_pow, map_mul, map_nsmul, map_pow, hg, he, Algebra.smul_def]

end

section CharZero

variable {k : Type u} [Field k] [CharZero k] {A : Type v} [CommRing A] [Algebra k A]
  [Algebra k[X] A] {m : ℕ}

variable (k A m) in
/-- The antiderivative `e^i ↦ e^(i+1) / (i+1)`. -/
def antiderivative : Thickening k A m →ₗ[A] Thickening k A (m + 1) :=
  ∑ i ∈ Finset.range m, (coeff k A m i).smulRight
    (algebraMap A _ (algebraMap k A (((i + 1 : ℕ) : k)⁻¹)) * eps k A (m + 1) ^ (i + 1))

omit [CharZero k] in
/-- The antiderivative of a power of `e`. -/
theorem antiderivative_eps_pow {j : ℕ} (hj : j < m) :
    antiderivative k A m (eps k A m ^ j) =
      algebraMap A _ (algebraMap k A (((j + 1 : ℕ) : k)⁻¹)) * eps k A (m + 1) ^ (j + 1) := by
  rw [antiderivative, LinearMap.sum_apply]
  refine (Finset.sum_eq_single j (fun i hi hij => ?_) fun h =>
    absurd (Finset.mem_range.2 hj) h).trans ?_
  · rw [LinearMap.smulRight_apply, coeff_eps_pow (Finset.mem_range.1 hi), if_neg hij]
    exact zero_smul A _
  · rw [LinearMap.smulRight_apply, coeff_eps_pow hj, if_pos rfl]
    exact one_smul A _

/-- The antiderivative is a section of the derivative. -/
theorem derivative_antiderivative (x : Thickening k A m) :
    derivative k A m (antiderivative k A m x) = x := by
  refine LinearMap.congr_fun (linearMap_ext (f := (derivative k A m).comp (antiderivative k A m))
    (g := LinearMap.id) fun j hj => ?_) x
  rw [LinearMap.comp_apply, LinearMap.id_apply, antiderivative_eps_pow hj,
    derivative_algebraMap_mul_eps_pow, Nat.add_sub_cancel, mul_smul_comm, ← smul_mul_assoc,
    ← map_nsmul, ← map_nsmul, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 j.succ_ne_zero),
    map_one, map_one, one_mul]

/-- **An element is its constant term plus the antiderivative of its derivative.** -/
theorem algebraMap_coeff_add_antiderivative (x : Thickening k A (m + 1)) :
    algebraMap A _ (coeff k A (m + 1) 0 x) + antiderivative k A m (derivative k A m x) = x := by
  refine LinearMap.congr_fun (linearMap_ext
    (f := (Algebra.linearMap A _).comp (coeff k A (m + 1) 0) +
      (antiderivative k A m).comp (derivative k A m)) (g := LinearMap.id) fun j hj => ?_) x
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
    Algebra.linearMap_apply, coeff_eps_pow m.succ_pos, derivative_eps_pow]
  rcases j with _ | j
  · simp
  · rw [if_neg j.succ_ne_zero.symm, map_zero, zero_add, Nat.add_sub_cancel, map_nsmul,
      antiderivative_eps_pow (Nat.lt_of_succ_lt_succ hj), ← smul_mul_assoc, ← map_nsmul,
      ← map_nsmul, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 j.succ_ne_zero), map_one,
      map_one, one_mul]

end CharZero

end LanglandsSpectral.Thickening

end
