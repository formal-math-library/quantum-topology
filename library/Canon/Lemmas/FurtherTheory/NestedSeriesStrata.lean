/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.IdempotentModel
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.StratumTransfer
import Canon.Lemmas.SkeinStructure.PlaneCurve.NestedPairs
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ.GeneratorChi
import Canon.PlaneCurve.HilbertSeries

/-!
# The nested series by numbers of generators

Over an ideal with `r` generators the nested scheme is the Grassmannian of the `m`-dimensional
quotients of `I/𝔪I`, so `χ(C^{[l ≤ l+m]})` is `∑ r, χ_r * r.choose m`, where `χ_r` belongs to the
stratum of `r` generators, and the binomial theorem turns the nested series into the series of
the integrals of `(1 - a²)^r`.

## Main results

* `FurtherTheory.eulerCharacteristic_nestedHilbertSpace_eq_finsum`
* `FurtherTheory.nestedHilbertSeries_eq_hilbertSeries`
-/

open AlgebraicTopology Module PlaneCurve SkeinStructure.Constructible
open LaurentPolynomial (T)

namespace FurtherTheory

/-- For each colength only finitely many numbers of generators occur. -/
theorem exists_bound_generatorStratum (f : convergentSeries) (l : ℕ) :
    ∃ K, ∀ r, K < r → IsEmpty (generatorStratum f l r) := by
  refine ⟨finrank ℂ (Truncation f (l + 1)), fun r hr => ⟨fun W => ?_⟩⟩
  obtain ⟨p, hp, -, hpr⟩ := W.2
  have := SkeinStructure.PlaneCurve.generatorCount_le_finrank (N := l + 1) (Nat.lt_succ_self l)
    (SkeinStructure.PlaneCurve.fst_mem_nestedPairs hp)
  omega

/-- The Euler characteristic of a nested scheme is a finite sum over the numbers of generators. -/
theorem eulerCharacteristic_nestedHilbertSpace_eq_sum (f : convergentSeries) (l m : ℕ) {K : ℕ}
    (hK : ∀ r, K < r → IsEmpty (generatorStratum f l r)) :
    eulerCharacteristic (nestedHilbertSpace f l m) =
      ∑ r ∈ Finset.range (K + 1),
        eulerCharacteristic (generatorStratum f l r) * (r.choose m : ℤ) := by
  have := finite_truncation f (l + 1 + m)
  let B := Module.finBasis ℂ (Truncation f (l + 1 + m))
  set D := finrank ℂ (Truncation f (l + 1 + m))
  rw [← eulerCharacteristic_nestedHilbertSpaceAt (N := l + 1 + m) (by omega),
    eulerCharacteristic_nestedHilbertSpaceAt_eq_sum (by omega) (by omega) B]
  have hc : ∀ r, chi (generatorPiece B l r) = eulerCharacteristic (generatorStratum f l r) :=
    fun r => ((eulerCharacteristic_generatorStratum (by omega) B r).trans
      (eulerCharacteristic_generatorPiece B (by omega)).2).symm
  have hD : ∀ r, D < r → IsEmpty (generatorStratum f l r) := fun r hr => ⟨fun W => by
    obtain ⟨p, hp, -, hpr⟩ := W.2
    have := SkeinStructure.PlaneCurve.generatorCount_le_finrank (N := l + 1 + m)
      (by omega : l < l + 1 + m) (SkeinStructure.PlaneCurve.fst_mem_nestedPairs hp)
    omega⟩
  simp only [hc]
  rw [Finset.sum_subset (s₂ := Finset.range (max D K + 1)) (Finset.range_mono (by omega))
      fun r _ hr => by
        have := hD r (by simpa using hr)
        rw [eulerCharacteristic_of_isEmpty, zero_mul],
    Finset.sum_subset (s₁ := Finset.range (K + 1)) (s₂ := Finset.range (max D K + 1))
      (Finset.range_mono (by omega)) fun r _ hr => by
        have := hK r (by simpa using hr)
        rw [eulerCharacteristic_of_isEmpty, zero_mul]]

/-- The Euler characteristic of `C^{[l ≤ l+m]}` is the sum over `r` of that of the stratum of
`r` generators times `r.choose m`, that of the Grassmannian fibre. -/
theorem eulerCharacteristic_nestedHilbertSpace_eq_finsum (f : convergentSeries) (l m : ℕ) :
    eulerCharacteristic (nestedHilbertSpace f l m) =
      ∑ᶠ r : ℕ, eulerCharacteristic (generatorStratum f l r) * (r.choose m : ℤ) := by
  obtain ⟨K, hK⟩ := exists_bound_generatorStratum f l
  rw [eulerCharacteristic_nestedHilbertSpace_eq_sum f l m hK,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (K + 1)) fun r hr => ?_]
  by_contra h
  have := hK r (by simpa using h)
  exact hr (by simp [eulerCharacteristic_of_isEmpty])

/-- The nested series of a germ is its series of the integrals of `(1 - a²)^r`, in every degree. -/
theorem nestedHilbertSeries_eq_hilbertSeries (f : convergentSeries) :
    nestedHilbertSeries f = hilbertSeries f := by
  unfold hilbertSeries nestedHilbertSeries
  congr 1
  ext n : 1
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs
  swap
  · rfl
  obtain ⟨K, hK⟩ := exists_bound_generatorStratum f (n / 2)
  have hsum := fun m => eulerCharacteristic_nestedHilbertSpace_eq_sum f (n / 2) m hK
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (K + 1)) fun m hm => ?_,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (K + 1)) fun r hr => ?_]
  · simp only [hsum, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [sub_eq_add_neg, add_comm (1 : LaurentPolynomial ℤ), add_pow, Finset.mul_sum,
      ← Finset.sum_subset (Finset.range_mono (Finset.mem_range.1 hr)) fun m _ hm => ?_]
    · exact Finset.sum_congr rfl fun m _ => by simp only [one_pow, mul_one]; ring
    · rw [Nat.choose_eq_zero_of_lt (by simpa using hm)]
      simp
  · by_contra h
    have := hK r (by simpa using h)
    exact hr (by simp [eulerCharacteristic_of_isEmpty])
  · by_contra h
    refine hm ?_
    dsimp only
    rw [hsum, Finset.sum_eq_zero fun r hr => ?_]
    · simp
    · rw [Nat.choose_eq_zero_of_lt (by simp at h hr; omega)]
      simp

end FurtherTheory
