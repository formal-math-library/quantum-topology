/-
The push-forward of the virtual class under the branch map.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchDegree
import Canon.Lemmas.GromovWitten.VirtualClass.ConstantValue
import Canon.Lemmas.GromovWitten.VirtualClass.Examples.GenericFibre

/-!
# The push-forward of the virtual class under the branch map

The branch divisor of a stable map of genus `g` and degree `d` to the sphere has the degree
`r = 2g + 2d - 2`.  The divisors of this degree form a projective space, and its dimension `r` is
the virtual dimension of the space of stable maps.  So the push-forward of the virtual class is a
multiple of the fundamental class.  The factor is the number of stable maps with `r` given different
branch points, one over the number of automorphisms for each.

## Main results

* `GromovWitten.FixedMaps.IsVirtualClass.apply_hyperplaneClass_pow`: the push-forward of the virtual
  class.
* `GromovWitten.FixedMaps.IsVirtualClass.apply_pointClass_eq_finsum`: the virtual class counts the
  stable maps over a general branch divisor.
-/

open AlgebraicTopology Finset Polynomial StableMappingClass.Moduli StableMappingClass.Recon
open scoped LaurentPolynomial Nat

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

/-- The integral of a power of the hyperplane class over the projective space, as a sum over the
fixed divisors. -/
theorem sum_prod_erase_inv_mul_pow {r i : ℕ} (hi : i ≤ r) :
    ∑ j : Fin (r + 1), (∏ k ∈ univ.erase j, (((j : ℕ) : ℂ) - (k : ℕ)))⁻¹ * ((j : ℕ) : ℂ) ^ i =
      if i = r then 1 else 0 := by
  have h := Lagrange.coeff_eq_sum (F := ℂ) (s := univ) (v := fun k : Fin (r + 1) => ((k : ℕ) : ℂ))
    (Nat.cast_injective.comp Fin.val_injective).injOn (P := X ^ i) (by
      rw [degree_X_pow, card_univ, Fintype.card_fin]
      exact_mod_cast Nat.lt_succ_iff.2 hi)
  rw [card_univ, Fintype.card_fin, Nat.add_sub_cancel, coeff_X_pow] at h
  simp only [eval_pow, eval_X, div_eq_inv_mul] at h
  rw [← h]
  exact if_congr eq_comm rfl rfl

variable {g d r : ℕ} {hd : 0 < d} {hr : r + 2 = 2 * g + 2 * d}
  {c : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹]}

/-- **The push-forward of the virtual class** to the space of branch divisors is a multiple of the
fundamental class: its value at the power `i` of the hyperplane class is the number of covers of
degree `d` with `r` given simple branch points if `i = r`, and zero if `i < r`. -/
theorem IsVirtualClass.apply_hyperplaneClass_pow (h : IsVirtualClass hd c) {i : ℕ}
    (hi : i ≤ r) : c (ComplexCohomology.pullback (homotopyQuotientMap id (branchMap hd hr)
      (branchMap_smul hd hr)) (hyperplaneClass r ^ i)) = LaurentPolynomial.C
        (if i = r then ((factorisations (fun _ : Fin d => 1) r).ncard / d ! : ℂ) else 0) := by
  have := StableMap.continuousSMul (g := g) (n := 0) hd
  set N := ((factorisations (fun _ : Fin d => 1) r).ncard / d ! : ℂ)
  have h1 (j : Fin (r + 1)) (i : ℕ) : localForm hd j (ComplexCohomology.pullback
      (homotopyQuotientMap id (branchMap hd hr) (branchMap_smul hd hr)) (hyperplaneClass r ^ i)) =
        (((j : ℕ) : ℂ) • X) ^ i * Polynomial.C N := by
    induction i with
    | zero =>
      rw [pow_zero, pow_zero, one_mul, map_one, localForm_one hd hr (Nat.lt_succ_iff.1 j.2)]
    | succ i ih =>
      rw [pow_succ, map_mul]
      refine (fixedForm_mul (fun Γ hj => graphPullback_hyperplaneClass hd hr Γ hj) _).trans ?_
      change ((j : ℕ) : ℂ) • (X * localForm hd j _) = _
      rw [ih, pow_succ', smul_mul_assoc, smul_mul_assoc, mul_assoc]
  refine eq_C_of_pointClass (branchMap_smul hd hr) h.1
    (((isVirtualClass_iff_hasLocalForms hd hr).1 h).2 · _) fun t ht => ?_
  have h2 (j : Fin (r + 1)) : ((((j : ℕ) : ℂ) • X) ^ i * Polynomial.C N).eval t =
      ((j : ℕ) : ℂ) ^ i * (t ^ i * N) := by
    rw [eval_mul, eval_pow, eval_smul, eval_X, eval_C, smul_eq_mul, mul_pow, mul_assoc]
  simp only [h1, h2, ← mul_assoc _ _ (t ^ i * N), ← sum_mul, sum_prod_erase_inv_mul_pow hi]
  split_ifs with h3
  · rw [h3, one_mul]
  · rw [zero_mul, mul_zero]

/-- **The virtual class counts the stable maps over a general branch divisor.**  Its value over a
fixed branch divisor is the number of stable maps with any `r` different branch points, one over the
number of automorphisms for each. -/
theorem IsVirtualClass.apply_pointClass_eq_finsum (h : IsVirtualClass hd c) (j : Fin (r + 1))
    {B : Multiset (OnePoint ℂ)} (hB : B.Nodup) (hc : B.card = r) :
    c (ComplexCohomology.pullback (homotopyQuotientMap id (branchMap hd hr)
      (branchMap_smul hd hr)) (pointClass j)) = LaurentPolynomial.C
        (∑ᶠ x ∈ {x : StableMap.Moduli g 0 d | x.branchPoints = B}, (x.cardAut : ℂ)⁻¹) := by
  obtain ⟨h1, h2⟩ := StableMap.Moduli.finsum_inv_cardAut hd hB (hc ▸ hr)
  have h3 := (Rat.castHom ℂ).toAddMonoidHom.map_finsum_mem
    (fun x : StableMap.Moduli g 0 d => (x.cardAut : ℚ)⁻¹) h1
  rw [h.apply_pointClass j, ← hc]
  exact congrArg LaurentPolynomial.C (by simpa using (congrArg _ h2).symm.trans h3)

end GromovWitten.FixedMaps
