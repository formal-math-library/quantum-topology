import Canon.Published3.Cluster.PointedFunction
import Canon.QuantumGroup.HernandezLeclerc.Proofs.ExpansionLeading

/-!
# Leading exponents of rational functions

## Main results

* `Published3.Links.LeadingExponent.hasLeadingExponent_iff_isPointed`: a rational function has the
  leading exponent `g`, in the sense of `Cluster.HasLeadingExponent`, when it is pointed at `g`.
-/

namespace Published3.Links.LeadingExponent

open MvPolynomial _root_.Cluster Matrix

/-- A product of powers of the monomials `ŷ_j` is a Laurent monomial. -/
theorem prod_yHat_pow {F : Type*} [Field F] {ι κ : Type*} [Fintype ι] [Fintype κ] {x : ι → F}
    (hx : ∀ i, x i ≠ 0) (B : Matrix ι κ ℤ) (n : κ → ℕ) :
    ∏ j, Cluster.yHat x B j ^ n j = ∏ i, x i ^ (B *ᵥ (Nat.cast ∘ n)) i := by
  classical
  simp only [Cluster.yHat, ← Finset.prod_pow]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mulVec, dotProduct]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add₀ (hx i), ih, zpow_mul,
      Function.comp_apply, zpow_natCast]

/-- **A rational function has the leading exponent `g`** exactly when it is pointed at `g` in the
official sense, for the seed of the indeterminates and coefficients in `ℚ`. -/
theorem hasLeadingExponent_iff_isPointed {m : ℕ} {ex : Finset (Fin m)} (B : Matrix (Fin m) ex ℤ)
    (z : FractionRing (MvPolynomial (Fin m) ℚ)) (g : Fin m → ℤ) :
    HasLeadingExponent B z g ↔ Cluster.IsPointed ℚ (indeterminateFamily m) B g z := by
  have hx (i : Fin m) : indeterminateFamily m i ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero i)
  refine (AddMonoidAlgebra.coeffEquiv.exists_congr fun P =>
    and_congr Iff.rfl (Eq.congr_right ?_)).symm
  rw [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [prod_yHat_pow hx, eq_ratCast, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (zpow_add₀ (hx i) _ _).symm

end Published3.Links.LeadingExponent
