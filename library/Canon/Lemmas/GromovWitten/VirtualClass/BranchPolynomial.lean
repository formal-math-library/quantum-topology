/-
The coefficients of the monic polynomial with given zeros.
-/
import Canon.Lemmas.GromovWitten.BranchMap.CentredPowerSum

/-!
# The monic polynomial with given zeros

The coefficients of the monic polynomial with the zeros `B` are coordinates of the multiset `B`.
They are homogeneous, and they are continuous wherever the power sums are.

## Main definitions

* `GromovWitten.rootCoeff`: the coefficients.

## Main results

* `GromovWitten.prod_X_sub_C_eq_sum_rootCoeff`: the polynomial.
* `GromovWitten.rootCoeff_map_mul`: the coefficients are homogeneous.
* `GromovWitten.eq_of_rootCoeff_eq`: the coefficients determine the zeros.
* `GromovWitten.natCast_mul_rootCoeff`: Newton's identities.
* `GromovWitten.tendsto_rootCoeff`: continuity.
-/

open Filter Polynomial Topology
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)

noncomputable section

namespace GromovWitten

/-- The coefficient of `X ^ (r - l)` in the **monic polynomial with the zeros** `B`, where `r` is
the number of zeros. -/
def rootCoeff (B : Multiset ℂ) (l : ℕ) : ℂ :=
  (-1) ^ l * B.esymm l

/-- The monic polynomial with given zeros. -/
theorem prod_X_sub_C_eq_sum_rootCoeff (B : Multiset ℂ) : (B.map fun b => X - C b).prod =
    ∑ l ∈ Finset.range (Multiset.card B + 1), C (rootCoeff B l) * X ^ (Multiset.card B - l) := by
  rw [Multiset.prod_X_sub_X_eq_sum_esymm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [rootCoeff, C_mul, C_pow, C_neg, C_1, mul_assoc]

/-- The polynomial is monic. -/
@[simp]
theorem rootCoeff_zero (B : Multiset ℂ) : rootCoeff B 0 = 1 := by
  simp [rootCoeff, Multiset.esymm]

/-- The coefficients are homogeneous. -/
theorem rootCoeff_map_mul (B : Multiset ℂ) (t : ℂ) (l : ℕ) :
    rootCoeff (B.map (t * ·)) l = t ^ l * rootCoeff B l := by
  rw [rootCoeff, rootCoeff, mul_left_comm]
  exact congrArg _ (B.pow_smul_esymm t l).symm

/-- **The coefficients determine the zeros.** -/
theorem eq_of_rootCoeff_eq {B B' : Multiset ℂ} (hcard : Multiset.card B = Multiset.card B')
    (h : ∀ l, 1 ≤ l → l ≤ Multiset.card B → rootCoeff B l = rootCoeff B' l) : B = B' := by
  have hprod : (B.map fun b => X - C b).prod = (B'.map fun b => X - C b).prod := by
    rw [prod_X_sub_C_eq_sum_rootCoeff, prod_X_sub_C_eq_sum_rootCoeff, hcard]
    refine Finset.sum_congr rfl fun l hl => ?_
    rcases Nat.eq_zero_or_pos l with rfl | h0
    · simp
    · rw [h l h0 (by rw [hcard]; exact Finset.mem_range_succ_iff.1 hl)]
  rw [← roots_multiset_prod_X_sub_C B, hprod, roots_multiset_prod_X_sub_C]

/-- **Newton's identities** for the coefficients and the power sums of the zeros. -/
theorem natCast_mul_rootCoeff (B : Multiset ℂ) (m : ℕ) : (m : ℂ) * rootCoeff B m =
    -∑ a ∈ antidiagonal m with a.1 < m, rootCoeff B a.1 * powerSum a.2 B := by
  obtain ⟨L, rfl⟩ := Quot.exists_rep B
  have hB : (Quot.mk _ L : Multiset ℂ) = Finset.univ.val.map L.get :=
    ((Fin.univ_val_map L.get).trans (congrArg _ (List.ofFn_get L))).symm
  have key := congrArg (MvPolynomial.aeval L.get) (MvPolynomial.mul_esymm_eq_sum (Fin L.length) ℂ m)
  simp only [map_mul, map_natCast, map_sum, map_pow, map_neg, map_one, MvPolynomial.psum,
    MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm, ← hB] at key
  have hp : ∀ l, powerSum l (Quot.mk _ L : Multiset ℂ) = ∑ i, L.get i ^ l := fun l => by
    rw [hB, powerSum_apply, Multiset.map_map]
    rfl
  simp only [rootCoeff, hp]
  rw [mul_left_comm, key, ← mul_assoc, ← pow_add, show m + (m + 1) = 2 * m + 1 by ring, pow_succ,
    pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]

/-- **Continuity**: the coefficients converge when the power sums of the zeros do. -/
theorem tendsto_rootCoeff {α : Type*} {F : Filter α} {B : α → Multiset ℂ} {B₀ : Multiset ℂ} {m : ℕ}
    (h : ∀ l, 1 ≤ l → l ≤ m → Tendsto (fun a => powerSum l (B a)) F (𝓝 (powerSum l B₀))) :
    Tendsto (fun a => rootCoeff (B a) m) F (𝓝 (rootCoeff B₀ m)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using tendsto_const_nhds
    have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have key : ∀ B, rootCoeff B m = (m : ℂ)⁻¹ *
        -∑ a ∈ antidiagonal m with a.1 < m, rootCoeff B a.1 * powerSum a.2 B := fun B => by
      rw [← natCast_mul_rootCoeff, inv_mul_cancel_left₀ hm']
    simp only [key]
    refine (tendsto_finsetSum _ fun a ha => ?_).neg.const_mul _
    obtain ⟨ha, ham⟩ := Finset.mem_filter.1 ha
    have ha := mem_antidiagonal.1 ha
    exact (ih a.1 ham fun l h1 h2 => h l h1 (by omega)).mul (h a.2 (by omega) (by omega))

end GromovWitten
