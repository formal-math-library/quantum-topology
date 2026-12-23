/-
The q-exponential of power series of the proofs is the official one.
-/
import Canon.Lemmas.Hadic.Exp
import Canon.Lemmas.Hadic.FormalSeriesComplete
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.DrinfeldJimbo

/-!
# The q-exponential of a power series

The q-exponential `Canon.FormalQuantumGroup.qExp` of the proofs is given by its coefficients, for
a power series over a `k`-algebra. It is the official q-exponential `Hadic.qExp` in the algebra
`Hadic.FormalSeries` of these series over `k⟦X⟧`.

## Main statements

* `Published2.Links.FormalUh.toPowerSeries_qExp`: the two q-exponentials agree.
* `Published2.Links.FormalUh.map_qExp`: the value of an algebra map on a q-exponential of the
  proofs.
-/

noncomputable section

open PowerSeries Hadic.FormalSeries

namespace Published2.Links.FormalUh

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- Multiples of a power of the variable are the series that begin with that power. -/
theorem exists_eq_X_pow_smul_iff {n : ℕ} {u : Hadic.FormalSeries A} :
    (∃ y : Hadic.FormalSeries A, u = (X ^ n : k⟦X⟧) • y) ↔
      ∀ m < n, coeff m (toPowerSeries u) = 0 := by
  rw [← X_pow_dvd_iff]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨toPowerSeries y, toPowerSeries_X_pow_smul n y⟩
  · rintro ⟨y, hy⟩
    exact ⟨toPowerSeries.symm y, toPowerSeries.injective (by
      rw [hy, toPowerSeries_X_pow_smul, RingEquiv.apply_symm_apply])⟩

/-- The q-exponential of the proofs is the official one, for every series `x` without constant
term and every base `p` whose numbers `(m)_p!` are units of `k⟦X⟧` as soon as they are units in
the algebra of the series: over a field this is every base, and over a commutative `ℚ`-algebra
every base with constant term `1`. -/
theorem toPowerSeries_qExp {p : k⟦X⟧}
    (hp : ∀ m : ℕ, IsUnit (algebraMap k⟦X⟧ (Hadic.FormalSeries A)
        (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l)) →
      IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l))
    {x : Hadic.FormalSeries A} (hx : constantCoeff (toPowerSeries x) = 0) :
    toPowerSeries (Hadic.qExp k p x) =
      Canon.FormalQuantumGroup.qExp p (toPowerSeries x) := by
  have hterm : ∀ m : ℕ, toPowerSeries (Hadic.qExpTerm k p x m) =
      Canon.FormalQuantumGroup.scalarSeries
        (Ring.inverse (∏ j ∈ Finset.range m, ∑ s ∈ Finset.range (j + 1), p ^ s)) *
          toPowerSeries x ^ m := fun m => by
    by_cases h : IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l)
    · rw [Hadic.qExpTerm_eq_smul k p h, toPowerSeries_smul, map_pow]
      rfl
    · rw [Hadic.qExpTerm, Ring.inverse_non_unit _ fun h' => h (hp m h'), Ring.inverse_non_unit _ h,
        map_zero, zero_mul, zero_mul, map_zero]
  have hzero : ∀ i m : ℕ, i < m → coeff i (toPowerSeries (Hadic.qExpTerm k p x m)) = 0 :=
    fun i m him => by
      have h : (X : PowerSeries A) ^ m ∣ toPowerSeries (Hadic.qExpTerm k p x m) := by
        rw [hterm]
        obtain ⟨y, hy⟩ := X_dvd_iff.2 hx
        refine ⟨Canon.FormalQuantumGroup.scalarSeries
          (Ring.inverse (∏ j ∈ Finset.range m, ∑ s ∈ Finset.range (j + 1), p ^ s)) * y ^ m, ?_⟩
        rw [hy, (commute_X y).symm.mul_pow, ← mul_assoc, ← mul_assoc]
        congr 1
        exact (commute_X_pow _ m).eq
      exact X_pow_dvd_iff.1 h i him
  rw [Hadic.qExp_eq_tsum]
  refine toPowerSeries.symm.injective ?_
  rw [RingEquiv.symm_apply_apply]
  refine Hadic.tsum_eq_of_hasSum k fun n => ⟨Finset.range n, fun G hG => ?_⟩
  refine exists_eq_X_pow_smul_iff.2 fun i hi => ?_
  rw [map_sub, map_sub, map_sum, map_sum, RingEquiv.apply_symm_apply,
    Canon.FormalQuantumGroup.qExp, coeff_mk, map_sum, sub_eq_zero]
  simp only [← hterm]
  refine Finset.sum_subset (fun m hm => hG ?_) fun m _ hm => hzero i m ?_
  · rw [Finset.mem_range] at hm ⊢
    omega
  · rw [Finset.mem_range] at hm
    omega

/-- An algebra map over `k⟦X⟧` from series to a separated algebra sends the q-exponential of the
proofs to the official one, at a base with constant term `1`. -/
theorem map_qExp [Algebra ℚ k] {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B] (f : Hadic.FormalSeries A →ₐ[k⟦X⟧] B) {p : k⟦X⟧}
    (hp : constantCoeff p = 1) {x : PowerSeries A} (hx : constantCoeff x = 0) :
    f (toPowerSeries.symm (Canon.FormalQuantumGroup.qExp p x)) =
      Hadic.qExp k p (f (toPowerSeries.symm x)) := by
  have hu := Hadic.isUnit_prod_sum_range_pow hp
  obtain ⟨y, hy⟩ := exists_eq_X_pow_smul_iff (k := k) (n := 1) (u := toPowerSeries.symm x) |>.2
    fun m hm => by
      rw [Nat.lt_one_iff.1 hm, RingEquiv.apply_symm_apply, coeff_zero_eq_constantCoeff_apply, hx]
  rw [← Hadic.map_qExp k f p hu ⟨y, by rw [hy, pow_one]⟩]
  refine congrArg f (toPowerSeries.injective ?_)
  rw [toPowerSeries_qExp (fun m _ => hu m) (by rwa [RingEquiv.apply_symm_apply]),
    RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

end Published2.Links.FormalUh
