/-
The Laurent polynomial algebra behind the Euler characteristic of knot Floer homology.
-/
import Canon.Lemmas.LaurentPolynomial.SeifertDeterminant
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The Euler characteristic of knot Floer homology: the algebra

The graded Euler characteristic `χ` of the hat knot Floer homology of a link, computed from a
grid diagram of grid number `n` with `l` components, is tied to the state sum `Z` of the grid
diagram by `χ(t) (1 - t⁻¹)^(n - l) = (-1)^(l - 1) Z(t)`.  The state sum is a determinant, which
is the Alexander determinant `Δ` of the Burau matrix of a braid on `m` strands with exponent sum
`e` whose closure is the link, up to a unit and a power of `T - T⁻¹` (here `t = T²`); and the
Conway polynomial `C` of the link is read off the same determinant.  This file holds the
elimination of `Z` and `Δ` between these identities.

* `KnotFloer.mapDomain_eq_pow_mul_aeval`: `χ(T²) = (T⁻¹ - T)^(l - 1) C(T - T⁻¹)`.

The substitution `t = T²` is written `AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i)`.
-/

open LaurentPolynomial

namespace KnotFloer

/-- The algebra behind the Euler characteristic of knot Floer homology.  Let `χ`, `Z` and `Δ` be
integral Laurent polynomials and `C` an integral polynomial with
`χ(t) (1 - t⁻¹)^(n - l) = (-1)^(l - 1) Z(t)`,
`Z(T²) = (-1)^(l - 1) T^(l - n + m - 1 - e) (T - T⁻¹)^(n - 1) Δ(T²)` and
`C(T - T⁻¹) = ε (t^⌊(m - 1 - e) / 2⌋ Δ)(T²)`, where `ε = 1` if `m - 1 - e` is even and `ε = -T`
otherwise.  If `m - 1 - e` and `l - 1` have the same parity, then
`χ(T²) = (T⁻¹ - T)^(l - 1) C(T - T⁻¹)`. -/
theorem mapDomain_eq_pow_mul_aeval {χ Z Δ : ℤ[T;T⁻¹]} {C : Polynomial ℤ} {n l m : ℕ} {e : ℤ}
    (hl : 1 ≤ l) (hln : l ≤ n) (hm : 1 ≤ m)
    (hχ : χ * (1 - T (-1)) ^ (n - l) = (-1) ^ (l - 1) * Z)
    (hZ : AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i) Z =
      (-1) ^ (l - 1) * T ((l : ℤ) - n + m - 1 - e) * (T 1 - T (-1)) ^ (n - 1) *
        AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i) Δ)
    (hC : Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) C =
      (if Even (((m - 1 : ℕ) : ℤ) - e) then 1 else -T 1) *
        AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i) (T ((((m - 1 : ℕ) : ℤ) - e) / 2) * Δ))
    (hpar : Even (((m - 1 : ℕ) : ℤ) - e - ((l : ℤ) - 1))) :
    AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i) χ =
      (T (-1) - T 1) ^ (l - 1) * Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) C := by
  have ha : (T 1 - T (-1) : ℤ[T;T⁻¹]) ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    exact absurd (AddMonoidAlgebra.single_left_injective one_ne_zero h) (by decide)
  set a : ℤ[T;T⁻¹] := T 1 - T (-1) with ha_def
  have hm1 : (((m - 1 : ℕ) : ℤ)) = (m : ℤ) - 1 := by omega
  -- the hypothesis on `χ`, with all exponents doubled
  have h1 := congrArg (AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ))) hχ
  simp only [map_mul, map_pow, map_sub, map_one, map_neg, mapDomainRingHom_mulLeft_two_apply,
    mapDomain_two_mul_T] at h1
  rw [hZ] at h1
  have h2 : (1 - T (2 * -1) : ℤ[T;T⁻¹]) = T (-1) * a := by
    rw [ha_def, mul_sub, ← T_add, ← T_add]
    norm_num
  have h3 : (n - 1 : ℕ) = (n - l) + (l - 1) := by omega
  have h4 : ((-1 : ℤ[T;T⁻¹]) ^ (l - 1)) * (-1) ^ (l - 1) = 1 := by
    rw [← mul_pow]
    norm_num
  have h5 : AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i) χ * (T ((l : ℤ) - n) * a ^ (n - l)) =
      (T ((m : ℤ) - 1 - e) * a ^ (l - 1) * AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i) Δ) *
        (T ((l : ℤ) - n) * a ^ (n - l)) := by
    have h6 : (T (-1) : ℤ[T;T⁻¹]) ^ (n - l) = T ((l : ℤ) - n) := by
      rw [T_pow]
      congr 1
      omega
    have h7 : (T ((l : ℤ) - n + m - 1 - e) : ℤ[T;T⁻¹]) = T ((m : ℤ) - 1 - e) * T ((l : ℤ) - n) := by
      rw [← T_add]
      congr 1
      ring
    rw [h2, mul_pow, h6] at h1
    rw [h1, h3, pow_add, h7]
    linear_combination (T ((m : ℤ) - 1 - e) * T ((l : ℤ) - n) * (a ^ (n - l) * a ^ (l - 1)) *
      AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i) Δ) * h4
  have h8 : (T ((l : ℤ) - n) * a ^ (n - l) : ℤ[T;T⁻¹]) ≠ 0 :=
    mul_ne_zero (isUnit_T _).ne_zero (pow_ne_zero _ ha)
  have hΔ : ∀ k : ℤ, AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i) (T k * Δ) =
      T (2 * k) * AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i) Δ := fun k => by
    rw [← mapDomainRingHom_mulLeft_two_apply, map_mul, mapDomainRingHom_mulLeft_two_apply,
      mapDomainRingHom_mulLeft_two_apply, mapDomain_two_mul_T]
  rw [mul_right_cancel₀ h8 h5, hC, hΔ]
  have h9 : (T (-1) - T 1 : ℤ[T;T⁻¹]) = -a := by rw [ha_def]; ring
  rw [h9]
  by_cases hev : Even (((m - 1 : ℕ) : ℤ) - e)
  · rw [if_pos hev, one_mul]
    have hl1 : Even (l - 1) := by
      have : Even ((l : ℤ) - 1) := by
        have := hev.sub hpar
        simpa using this
      have h10 : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by omega
      rw [← h10] at this
      exact (Int.even_coe_nat _).mp this
    rw [hl1.neg_pow, Int.two_mul_ediv_two_of_even hev, hm1]
    ring
  · rw [if_neg hev]
    have hodd : Odd (((m - 1 : ℕ) : ℤ) - e) := Int.not_even_iff_odd.mp hev
    have hl1 : Odd (l - 1) := by
      have : Odd ((l : ℤ) - 1) := by
        have := hodd.sub_even hpar
        simpa using this
      have h10 : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by omega
      rw [← h10] at this
      exact (Int.odd_coe_nat _).mp this
    have h11 : 2 * ((((m - 1 : ℕ) : ℤ) - e) / 2) = (m : ℤ) - 1 - e - 1 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    have h12 : (T ((m : ℤ) - 1 - e) : ℤ[T;T⁻¹]) = T 1 * T ((m : ℤ) - 1 - e - 1) := by
      rw [← T_add]
      congr 1
      ring
    rw [hl1.neg_pow, h11, h12]
    ring

end KnotFloer
