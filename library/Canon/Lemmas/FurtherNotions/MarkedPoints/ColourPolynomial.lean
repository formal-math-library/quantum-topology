/-
The polynomials whose roots are the scalars of the colours of a level.
-/
import Canon.Lemmas.QuantumRep.Colour
import Canon.Lemmas.Skein.Chebyshev
import Canon.Lemmas.WRT.ChebyshevQInt
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The polynomials of the colours

At a primitive `4r`-th root of unity `A` the scalars `λ_k` of the colours `k ≤ r - 2` are the roots
of the Chebyshev polynomial `S_{r-1}`.  At a primitive `2r`-th root of unity, `r` odd, those of the
even colours are the common roots of `S_{r-1}` and `T_r + 2`.

## Main results

* `FurtherNotions.MarkedPoints.nodal_colours`: the polynomial of the colours of the SU(2) theory.
* `FurtherNotions.MarkedPoints.nodal_evenColours_mem`: the polynomial of the colours of the SO(3)
  theory lies in every ideal that contains `S_{r-1}` and `T_r + 2`.
-/

open Polynomial QuantumRep

namespace FurtherNotions.MarkedPoints

/-- Let an ideal of polynomials contain a polynomial with simple roots.  The polynomial with the
simple roots `v j`, `j ∈ T`, lies in the ideal if every other root of the first one is no common
root of the ideal. -/
theorem nodal_mem_of_forall_eval_ne_zero {k κ κ' : Type*} [Field k] {J : Ideal k[X]}
    {T' : Finset κ'} {v' : κ' → k} (hv' : Set.InjOn v' T') (hJ : Lagrange.nodal T' v' ∈ J)
    {T : Finset κ} {v : κ → k}
    (h : ∀ i ∈ T', (∀ j ∈ T, v j ≠ v' i) → ∃ g ∈ J, g.eval (v' i) ≠ 0) :
    Lagrange.nodal T v ∈ J := by
  classical
  by_contra hN
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (J.colon {Lagrange.nodal T v}) fun htop => by
    have h1 := (Ideal.eq_top_iff_one _).1 htop
    rw [Submodule.mem_colon_singleton, one_smul] at h1
    exact hN h1
  have hcol : ∀ f, f * Lagrange.nodal T v ∈ J → f ∈ M := fun f hf =>
    hle (Submodule.mem_colon_singleton.2 hf)
  have hf := hcol _ (J.mul_mem_right _ hJ)
  rw [Lagrange.nodal, hM.isPrime.prod_mem_iff] at hf
  obtain ⟨i, hi, hX⟩ := hf
  have hev : ∀ g ∈ M, g.eval (v' i) = 0 := fun g hg => by
    by_contra hne
    refine hM.ne_top (M.eq_top_of_isUnit_mem ?_ (isUnit_C.2 (isUnit_iff_ne_zero.2 hne)))
    obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := v' i) (p := g)
    rw [show C (g.eval (v' i)) = g - (X - C (v' i)) * q by rw [← hq]; ring]
    exact M.sub_mem hg (M.mul_mem_right _ hX)
  by_cases hj : ∀ j ∈ T, v j ≠ v' i
  · obtain ⟨g, hg, hne⟩ := h i hi hj
    exact hne (hev g (hcol g (J.mul_mem_right _ hg)))
  · push Not at hj
    obtain ⟨j, hj, hji⟩ := hj
    have hmul : (∏ l ∈ T'.erase i, (X - C (v' l))) * Lagrange.nodal T v =
        Lagrange.nodal T' v' * ∏ l ∈ T.erase j, (X - C (v l)) := by
      rw [Lagrange.nodal, Lagrange.nodal, ← Finset.mul_prod_erase T _ hj,
        ← Finset.mul_prod_erase T' _ hi, hji]
      ring
    have h0 := hev _ (hcol _ (hmul ▸ J.mul_mem_right _ hJ))
    rw [eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨l, hl, h0⟩ := h0
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h0
    exact (Finset.mem_erase.1 hl).1 (hv' (Finset.mem_erase.1 hl).2 hi h0.symm)

/-- **The polynomial of the colours of the SU(2) theory.**  At a primitive `4r`-th root of unity
the scalars of the colours `k ≤ r - 2` are the roots of `S_{r-1}`, each of multiplicity one. -/
theorem nodal_colours {K : Type*} [Field K] {A : K} {r : ℕ} (hr : 1 ≤ r)
    (hA : IsPrimitiveRoot A (4 * r)) :
    Lagrange.nodal (colours r) (peripheralValue A) = Chebyshev.S K ((r : ℤ) - 1) := by
  have hA0 : A ≠ 0 := hA.ne_zero (by omega)
  have hS : Chebyshev.S K ((r : ℤ) - 1) = Chebyshev.S K ((r - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hr, Nat.cast_one]
  have hdeg : (Lagrange.nodal (colours r) (peripheralValue A)).natDegree = r - 1 := by
    rw [Lagrange.natDegree_nodal, card_colours]
  rw [hS]
  refine (eq_of_monic_of_dvd_of_natDegree_le (Lagrange.nodal_monic) (Chebyshev.monic_S_natCast K _)
    (Finset.prod_dvd_of_coprime (fun c hc c' hc' hne => ?_) fun c hc => ?_)
    (by rw [hdeg, Chebyshev.natDegree_S_natCast])).symm
  · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun h => hne
      (peripheralValue_injOn_colours hA hc hc' h)).isUnit
  · have hc' : c + 2 ≤ r := mem_colours.1 hc
    set u : Kˣ := Units.mk0 (A ^ (2 * c + 2)) (pow_ne_zero _ hA0) with hu
    have huv : (u : K) = A ^ (2 * c + 2) := rfl
    have hsq : (u : K) - (u : K)⁻¹ ≠ 0 := fun h => by
      have h1 : (u : K) * u = 1 := (mul_eq_one_iff_eq_inv₀ u.ne_zero).2 (sub_eq_zero.1 h)
      rw [huv, ← pow_add] at h1
      have := Nat.le_of_dvd (by omega) ((hA.pow_eq_one_iff_dvd _).1 h1)
      omega
    have hpow : u ^ (2 * (r : ℤ)) = 1 := by
      refine Units.ext ?_
      rw [show (2 * (r : ℤ)) = ((2 * r : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        Units.val_pow_eq_pow_val, huv, ← pow_mul, Units.val_one,
        show (2 * c + 2) * (2 * r) = 4 * r * (c + 1) by ring, pow_mul, hA.pow_eq_one, one_pow]
    rw [dvd_iff_isRoot, IsRoot.def, peripheralValue, neg_add', inv_pow, ← huv,
      ← Units.val_inv_eq_inv_val, WRT.eval_S_neg_qInt_two, Nat.cast_sub hr, Nat.cast_one,
      sub_add_cancel, (QuantumGroup.qInt_eq_zero_iff u hsq r).2 hpow, mul_zero]

/-- If `A` is a primitive `2r`-th root of unity and `r` is odd, then `iA` is a primitive `4r`-th
root of unity. -/
theorem isPrimitiveRoot_I_mul {A : ℂ} {r : ℕ} (hr : Odd r) (hA : IsPrimitiveRoot A (2 * r)) :
    IsPrimitiveRoot (Complex.I * A) (4 * r) := by
  have hAr : A ^ r = -1 :=
    (hA.pow (by have := hr.pos; omega) (mul_comm 2 r)).eq_neg_one_of_two_right
  refine ⟨by rw [mul_pow, pow_mul, Complex.I_pow_four, one_pow, one_mul,
    show 4 * r = 2 * r * 2 by ring, pow_mul, hA.pow_eq_one, one_pow], fun l hl => ?_⟩
  have h4 : 4 ∣ l := by
    have h1 : Complex.I ^ ((r + 2) * l) = 1 := by
      have h := congrArg (· ^ r) hl
      simp only [one_pow] at h
      rw [← pow_mul, mul_pow, mul_comm l r, pow_mul A, hAr, ← Complex.I_sq, ← pow_mul,
        ← pow_add] at h
      rw [← h]
      ring_nf
    rw [Complex.isPrimitiveRoot_I.pow_eq_one_iff_dvd] at h1
    exact (Nat.Coprime.dvd_mul_left (Nat.Coprime.pow_left 2
      ((Nat.coprime_two_left).2 (hr.add_even even_two)) : Nat.Coprime (2 ^ 2) (r + 2))).1 h1
  have hrl : r ∣ l := by
    have h := congrArg (· ^ 4) hl
    simp only [one_pow] at h
    rw [← pow_mul, mul_pow, mul_comm l 4, pow_mul Complex.I, Complex.I_pow_four, one_pow, one_mul,
      hA.pow_eq_one_iff_dvd, show 4 * l = 2 * (2 * l) by ring] at h
    exact (Nat.Coprime.dvd_mul_left ((Nat.coprime_two_right).2 hr)).1
      (Nat.dvd_of_mul_dvd_mul_left two_pos h)
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_left 2
    ((Nat.coprime_two_left).2 hr) : Nat.Coprime (2 ^ 2) r) h4 hrl

/-- **The polynomial of the colours of the SO(3) theory.**  Let `A` be a primitive `2r`-th root of
unity, `r` odd.  The polynomial whose roots are the scalars of the even colours up to `r - 3`, each
of multiplicity one, lies in every ideal that contains `S_{r-1}` and `T_r + 2`. -/
theorem nodal_evenColours_mem {A : ℂ} {r : ℕ} (hr : Odd r) (hA : IsPrimitiveRoot A (2 * r))
    {J : Ideal ℂ[X]} (hS : Chebyshev.S ℂ ((r : ℤ) - 1) ∈ J) (hC : Chebyshev.C ℂ r + 2 ∈ J) :
    Lagrange.nodal (evenColours r) (peripheralValue A) ∈ J := by
  have hB := isPrimitiveRoot_I_mul hr hA
  have hA0 : A ≠ 0 := hA.ne_zero (by have := hr.pos; omega)
  rw [← nodal_colours hr.pos hB] at hS
  refine nodal_mem_of_forall_eval_ne_zero (peripheralValue_injOn_colours hB) hS fun c hc hne =>
    ⟨_, hC, ?_⟩
  have hB2 : (Complex.I * A) ^ (2 * c + 2) = (-1) ^ (c + 1) * A ^ (2 * c + 2) := by
    rw [mul_pow, show 2 * c + 2 = 2 * (c + 1) by ring, pow_mul Complex.I, Complex.I_sq]
  have hB2' : (Complex.I * A)⁻¹ ^ (2 * c + 2) = (-1) ^ (c + 1) * A⁻¹ ^ (2 * c + 2) := by
    rw [inv_pow, hB2, mul_inv, ← inv_pow, ← inv_pow, inv_neg_one]
  have hA2 : (A ^ (2 * c + 2)) ^ r = 1 := by
    rw [← pow_mul, show (2 * c + 2) * r = 2 * r * (c + 1) by ring, pow_mul, hA.pow_eq_one, one_pow]
  rcases Nat.even_or_odd c with hce | hco
  · have hv : peripheralValue (Complex.I * A) c = A ^ (2 * c + 2) + A⁻¹ ^ (2 * c + 2) := by
      rw [peripheralValue, hB2, hB2', (hce.add_one).neg_one_pow]
      ring
    rw [eval_add, hv, Chebyshev.eval_C_add_of_mul_eq_one (by
      rw [← mul_pow, mul_inv_cancel₀ hA0, one_pow]), hA2, inv_pow, inv_pow, hA2]
    norm_num
  · refine absurd ?_ (hne (r - 2 - c) ?_)
    · rw [peripheralValue_mirror hA.pow_eq_one (mem_colours.1 hc), peripheralValue, peripheralValue,
        hB2, hB2', (hco.add_one).neg_one_pow, one_mul, one_mul]
    · have := mem_colours.1 hc
      refine mem_evenColours.2 ⟨?_, by omega⟩
      obtain ⟨a, rfl⟩ := hr
      obtain ⟨b, rfl⟩ := hco
      exact ⟨a - b - 1, by omega⟩

end FurtherNotions.MarkedPoints
