/-
The integrals of all Chern classes of the obstructions over the virtual class.
-/
import Canon.Lemmas.GromovWitten.Proofs.AnyLift
import Canon.Lemmas.GromovWitten.VirtualClass.ConifoldVirtual

/-!
# The total Chern class of the obstructions of the resolved conifold

The integral of the Euler class of the bundle of the spaces `H¹(C, f^*(O(-1) ⊕ O(-1)))` over the
virtual class is the number `conifoldInvariant`, for every action of the multiplicative group on the
two line bundles.  An action with other weights changes the Euler class by the lower Chern classes
times powers of the parameter, so these have the integral zero.

## Main results

* `GromovWitten.FixedMaps.IsVirtualClass.apply_chernClass`: the integrals of the Chern classes.
-/

open Finset StableMappingClass.Recon StatementNotions.GromovWitten

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction VirtualClass.scalarAction

variable {g d r : ℕ}

/-- **Only the Euler class has an integral**: of the equivariant Chern classes `k i` of the bundle
of the spaces `H¹(C, f^*(O(-1) ⊕ O(-1)))` the last one has the integral `conifoldInvariant g d` over
the virtual class, and the others have the integral zero. -/
theorem IsVirtualClass.apply_chernClass {hd : 0 < d} {c} (hc : IsVirtualClass hd c)
    (hr : r + 2 = 2 * g + 2 * d) {w : Fin 2 → ℤ} {k}
    (hk : IsChernClasses (conifoldObstruction g hd w) r k) (i : ℕ) :
    c (k i) = if i = r then LaurentPolynomial.C (conifoldInvariant g d : ℂ) else 0 := by
  have := StableMap.continuousSMul hd (g := g) (n := 0)
  have h1 : ∀ n x, c (x * mapParameter hd ^ n) = LaurentPolynomial.T 1 ^ n * c x := fun n => by
    induction n with
    | zero => simp
    | succ n ih => exact fun x => by rw [pow_succ, ← mul_assoc, hc.1, ih, pow_succ', mul_assoc]
  have h2 : ∀ s : ℂ, ∑ j ∈ range (r + 1), s ^ (r - j) • (LaurentPolynomial.T 1 ^ (r - j) *
      c (k j)) = LaurentPolynomial.C (conifoldInvariant g d : ℂ) := fun s => by
    rw [← AnyLift.virtualIntegral_eq_conifoldInvariant g hd one_ne_zero (s + w 0) (s + w 1)]
    simp only [← h1, ← map_smul]
    rw [← map_sum]
    refine ((isVirtualClass_iff_hasLocalForms hd hr).1 hc).apply_eq_virtualIntegral
      (fun i => s + w i) fun Γ t ht => ?_
    have h3 := sum_eval_graphPullback_chernClass hd Γ w (by
      rw [Fintype.card_fin]
      omega) hk ht (s * t)
    simp only [← add_mul] at h3
    rw [← h3, map_sum, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun j _ => ?_
    have h4 : graphPullback hd Γ (mapParameter hd) = Polynomial.X :=
      graphPullback_borelParameter hd Γ
    rw [map_smul, map_mul, map_pow, h4, Polynomial.eval_smul, Polynomial.eval_mul_X_pow, ← map_pow,
      ← Algebra.commutes, ← Algebra.smul_def, smul_smul, mul_pow]
  have h3 : chernPolynomial (fun j => LaurentPolynomial.T 1 ^ (r - j) * c (k j)) r =
      Polynomial.C (LaurentPolynomial.C (conifoldInvariant g d : ℂ)) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
      (FaithfulSMul.algebraMap_injective ℂ (LaurentPolynomial ℂ))).mono ?_)
    rintro _ ⟨s, rfl⟩
    refine Eq.trans ?_ ((h2 s).trans Polynomial.eval_C.symm)
    rw [chernPolynomial, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
      mul_comm, ← Algebra.smul_def]
  rcases lt_or_ge r i with hi | hi
  · rw [hk.2.2.1 i hi, map_zero, if_neg hi.ne']
  have h4 := congrArg (Polynomial.coeff · (r - i)) h3
  simp only [chernPolynomial, coeff_sum_sub _ hi, Polynomial.coeff_C] at h4
  rcases hi.eq_or_lt with rfl | hi
  · simpa using h4
  · rw [if_neg (Nat.sub_ne_zero_of_lt hi)] at h4
    rw [if_neg hi.ne, ((LaurentPolynomial.isUnit_T 1).pow (r - i)).mul_right_eq_zero.1 h4]

end GromovWitten.FixedMaps
