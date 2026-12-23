/-
The Krull dimension along an injective integral map.
-/
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.Basic

/-!
# Integral extensions preserve the Krull dimension

If `S` is integral over `R` and contains it, chains of primes of `S` contract to chains of primes
of `R`, and chains of primes of `R` lift by lying over and going up.

## Main results

* `ringKrullDim_eq_of_isIntegral_of_injective`: the equality.
-/

/-- An injective integral map preserves the Krull dimension. -/
theorem ringKrullDim_eq_of_isIntegral_of_injective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (h : Function.Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  refine le_antisymm ?_ ?_
  · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) fun P Q hPQ =>
      Ideal.IsIntegral.comap_lt_comap hPQ
  · refine iSup_le fun l => ?_
    have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 h
    obtain ⟨⟨P, hP, hPl⟩⟩ := Ideal.nonempty_primesOver (S := S) l.head.asIdeal
    obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    exact hL ▸ Order.LTSeries.length_le_krullDim L
