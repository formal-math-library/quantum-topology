/-
Formal power series over a noncommutative algebra form a separated and complete algebra.
-/
import Canon.Hadic.FormalSeries
import Canon.Lemmas.Hadic.Basic

/-!
# The algebra `S[[h]]` is complete

The algebra `Hadic.FormalSeries S` over `k⟦X⟧` is separated and complete for the `h`-adic
topology: a series of scalars acts through its image in `S[[h]]`, the power `Xⁿ` as the
multiplication by `hⁿ`.
-/

open PowerSeries TensorProduct

namespace Hadic

namespace FormalSeries

variable {S : Type*} [Ring S] {k : Type*} [CommRing k] [Algebra k S]

/-- A series of scalars acts as the series with the same coefficients, seen in `S`. -/
theorem algebraMap_apply (r : k⟦X⟧) :
    toPowerSeries (algebraMap k⟦X⟧ (FormalSeries S) r) = PowerSeries.map (algebraMap k S) r :=
  rfl

/-- The action of a series of scalars is the multiplication by its image. -/
theorem toPowerSeries_smul (r : k⟦X⟧) (x : FormalSeries S) :
    toPowerSeries (r • x) = PowerSeries.map (algebraMap k S) r * toPowerSeries x :=
  rfl

/-- The power `Xⁿ` acts as the multiplication by `hⁿ`. -/
theorem toPowerSeries_X_pow_smul (n : ℕ) (x : FormalSeries S) :
    toPowerSeries ((X ^ n : k⟦X⟧) • x) = (X : PowerSeries S) ^ n * toPowerSeries x := by
  rw [toPowerSeries_smul, map_pow, map_X]

/-- The algebra `S[[h]]` is separated and complete for the `h`-adic topology. -/
instance isAdicComplete : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (FormalSeries S) where
  toIsHausdorff := (isHausdorff_span_iff (X : k⟦X⟧)).2 fun x hx => by
    apply toPowerSeries.injective
    ext m
    obtain ⟨y, hy⟩ := hx (m + 1)
    rw [hy, toPowerSeries_X_pow_smul, map_zero, map_zero, coeff_X_pow_mul', if_neg (by omega)]
  toIsPrecomplete := (isPrecomplete_span_iff (X : k⟦X⟧)).2 fun b => by
    refine ⟨toPowerSeries.symm (PowerSeries.mk fun m =>
      ∑ i ∈ Finset.range (m + 1), coeff (m - i) (toPowerSeries (b i))), fun n => ?_⟩
    have hdvd : (X : PowerSeries S) ^ n ∣ toPowerSeries (toPowerSeries.symm (PowerSeries.mk fun m =>
        ∑ i ∈ Finset.range (m + 1), coeff (m - i) (toPowerSeries (b i))) -
          ∑ i ∈ Finset.range n, (X ^ i : k⟦X⟧) • b i) := by
      rw [X_pow_dvd_iff]
      intro m hm
      rw [map_sub, map_sum, map_sub, map_sum, RingEquiv.apply_symm_apply, coeff_mk, sub_eq_zero]
      have hsub : Finset.range (m + 1) ⊆ Finset.range n :=
        Finset.range_subset_range.2 (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [toPowerSeries_X_pow_smul, coeff_X_pow_mul', if_pos (by
          have := Finset.mem_range.1 hi; omega)]
      · intro i _ hi
        rw [toPowerSeries_X_pow_smul, coeff_X_pow_mul', if_neg (by
          intro h; exact hi (Finset.mem_range.2 (by omega)))]
    obtain ⟨y, hy⟩ := hdvd
    refine ⟨toPowerSeries.symm y, toPowerSeries.injective ?_⟩
    rw [hy, toPowerSeries_X_pow_smul, RingEquiv.apply_symm_apply]

end FormalSeries

end Hadic
