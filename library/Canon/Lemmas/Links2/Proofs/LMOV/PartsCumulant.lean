/-
The cumulants of the parts of a monomial and the free energy of a link.
-/
import Canon.Lemmas.Checks.LMOV
import Canon.Lemmas.LMOV.Assembly.Regularity
import Canon.Published2.LinkFreeEnergy

/-!
# Cumulants of the parts of a monomial

For the invariants of a link with `k` components the proofs take the cumulants of the parts of a
tuple `μ` of partitions.  They are the coefficients of the official free energy, times the product
`z_μ` of the orders of the centralisers.

## Main results

* `Published2.Links.LMOV.partsCumulant_eq`
-/

open Homfly LMOV Published2.LinkFreeEnergy

namespace Published2.Links.LMOV

/-- **The cumulants of the parts are the coefficients of the free energy**, for all invariants `W`
and every monomial other than `1`: the cumulant of the parts of the monomial `p_μ(x)` is `z_μ` times
the coefficient of `p_μ(x)` in the official free energy. -/
theorem partsCumulant_eq {k : ℕ} (W : (Fin k → YoungDiagram) → AQField) {n : Fin k × ℕ →₀ ℕ}
    (hn : n ≠ 0) : Assembly.partsCumulant W n =
      (∏ i, (SymmetricFunction.cycleTypeCentralizer (n.curry i) : AQField)) *
        MvPowerSeries.coeff n (freeEnergy W) := by
  have h0 : MvPowerSeries.constantCoeff (partitionFunction W - .C (W fun _ => ⊥)) = 0 := by
    simp [constantCoeff_partitionFunction]
  have hF : MvPowerSeries.constantCoeff (freeEnergy W) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero h0 _ PowerSeries.constantCoeff_log
  have he := Checks.LMOV.exp_subst_log_subst (Z := 1 + (partitionFunction W - .C (W fun _ => ⊥)))
    (by rw [map_add, map_one, h0, add_zero])
  rw [add_sub_cancel_left] at he
  have h := Cumulant.cumulant_symmetryFactor_mul_coeff_exp partSize Sigma.fst hF
    (Cumulant.parts_nonempty hn)
  rw [Cumulant.exponentOf_fst_parts, ← prod_cycleTypeCentralizer_eq] at h
  refine (Cumulant.cumulant_congr fun B _ ⟨b, hb⟩ => congrArg _ ?_).trans h
  have hm : Cumulant.exponentOf Sigma.fst B ≠ 0 := by
    rw [← Finset.insert_erase hb, Cumulant.exponentOf_insert _ (Finset.notMem_erase b B)]
    simp
  change MvPowerSeries.coeff _ (partitionFunction W) = _
  rw [freeEnergy, he, map_add, map_sub, MvPowerSeries.coeff_one, MvPowerSeries.coeff_C, if_neg hm,
    if_neg hm, sub_zero, zero_add]

end Published2.Links.LMOV
