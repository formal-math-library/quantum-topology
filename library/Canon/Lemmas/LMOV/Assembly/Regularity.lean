/-
The BPS functions have no poles at roots of unity beyond the double pole at `q = ±1`.
-/
import Canon.Lemmas.LMOV.Assembly.Criterion
import Canon.Lemmas.LMOV.Assembly.FreeEnergy
import Canon.Lemmas.LMOV.Assembly.Moebius

/-!
# Regularity of the BPS functions

Suppose the cumulants of the power-sum coefficients of `W`, divided by the factors
`∏ (q⁻ᵐ - qᵐ)` of their parts, obey the bounds at all roots of unity: where `q²` has order
`o ≥ 2`, regular unless `o` divides all parts and then congruent to `o ^ (l - 1)` times the `o`-th
operation of the quotient with the parts divided by `o`, and at `q = ±1` poles of order at most
two.  Then `z² P_B` is regular at every root of unity.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Assembly.genusVariable_sq_mul_bps_mem_rootRing`: the regularity in the local rings.
* `LMOV.Assembly.isRegular_bps`: the same as the hypothesis of the criterion.
-/

noncomputable section

namespace LMOV.Assembly

open Homfly Finset

variable {k : ℕ}

/-- The cumulant of the parts of a monomial for the power-sum coefficients of the generating
series. -/
def partsCumulant (W : (Fin k → YoungDiagram) → AQField) (n : Fin k × ℕ →₀ ℕ) : AQField :=
  Cumulant.cumulant
    (fun S => Cumulant.symmetryFactor partSize (Cumulant.exponentOf Sigma.fst S) *
      partitionFunction W (Cumulant.exponentOf Sigma.fst S)) (Cumulant.parts n)

/-- The bounds on the cumulants at all roots of unity. -/
structure HasRootBounds (W : (Fin k → YoungDiagram) → AQField) : Prop where
  /-- Where the order of `q²` does not divide all parts there is no pole. -/
  mem_of_not_dvd : ∀ n : Fin k × ℕ →₀ ℕ, n ≠ 0 → ∀ (N : ℕ) [NeZero N], ¬N ∣ 2 →
    ¬N / N.gcd 2 ∣ partsGcd n → partsCumulant W n / partsFactor n ∈ rootRing N
  /-- Where it divides all parts there is the congruence. -/
  sub_mem_of_dvd : ∀ n : Fin k × ℕ →₀ ℕ, n ≠ 0 → ∀ (N : ℕ) [NeZero N], ¬N ∣ 2 →
    N / N.gcd 2 ∣ partsGcd n → partsCumulant W n / partsFactor n -
      ((N / N.gcd 2 : ℕ) : AQField) ^ ((Cumulant.parts n).card - 1) *
        AQField.adams (N / N.gcd 2) (partsCumulant W (divideParts (N / N.gcd 2) n) /
          partsFactor (divideParts (N / N.gcd 2) n)) ∈ rootRing N
  /-- At `q = ±1` the pole has order at most two. -/
  sq_mul_mem : ∀ n : Fin k × ℕ →₀ ℕ, n ≠ 0 → ∀ (N : ℕ) [NeZero N], N ∣ 2 →
    genusVariable ^ 2 * (partsCumulant W n / partsFactor n) ∈ rootRing N

/-- The symmetry factor is rational, so its inverse lies in every local ring. -/
theorem inv_symmetryFactor_mem_rootRing (n : Fin k × ℕ →₀ ℕ) (N : ℕ) [NeZero N] :
    (Cumulant.symmetryFactor partSize n)⁻¹ ∈ rootRing N := by
  have h : Cumulant.symmetryFactor partSize n =
      algebraMap ℚ AQField (n.prod fun p e => (e.factorial : ℚ) * ((p.2 : ℚ) + 1) ^ e) := by
    simp [Cumulant.symmetryFactor, partSize]
  rw [h, ← map_inv₀]
  exact (rootRing N).algebraMap_mem _

/-- Dividing the parts keeps their number. -/
theorem card_parts_divideParts (d : ℕ) (n : Fin k × ℕ →₀ ℕ) :
    (Cumulant.parts (divideParts d n)).card = (Cumulant.parts n).card := by
  rw [card_parts_eq_sum, card_parts_eq_sum, divideParts,
    Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]

/-- The coefficients of the free energy over the factors of the parts, times `z²`. -/
theorem genusVariable_sq_mul_partitionFunction_mem_rootRing
    {W f : (Fin k → YoungDiagram) → AQField} (hWf : IsFreeEnergyFamily W f)
    (hb : HasRootBounds W) {n : Fin k × ℕ →₀ ℕ} (hn : n ≠ 0) (N : ℕ) [NeZero N] :
    genusVariable ^ 2 * (partitionFunction f n / partsFactor n) ∈ rootRing N := by
  set g := partsGcd n
  have hg : 0 < g := partsGcd_pos hn
  set H : ℕ → AQField := fun m => partsCumulant W (divideParts (g / m) n) /
    partsFactor (divideParts (g / m) n) with hH
  have hdiv : ∀ m, m ∣ g → divideParts (g / m) n ≠ 0 ∧ partsGcd (divideParts (g / m) n) = m ∧
      (Cumulant.parts (divideParts (g / m) n)).card = (Cumulant.parts n).card := fun m hm => by
    refine ⟨fun h => hn ?_, ?_, card_parts_divideParts _ _⟩
    · rw [← mapDomain_scalePart_divideParts (Nat.div_dvd_of_dvd hm), h, Finsupp.mapDomain_zero]
    · rw [partsGcd_divideParts hn (Nat.div_dvd_of_dvd hm), Nat.div_div_self hm hg.ne']
  suffices h : genusVariable ^ 2 * ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : AQField) *
      (d : AQField) ^ ((Cumulant.parts n).card - 1) * AQField.adams d (H (g / d)) ∈ rootRing N by
    have he := symmetryFactor_mul_partitionFunction_eq hWf hn
    rw [mul_comm, ← eq_div_iff_mul_eq (symmetryFactor_partSize_ne_zero n)] at he
    have hm := mul_mem (inv_symmetryFactor_mem_rootRing n N) h
    convert hm using 1
    rw [he]
    simp only [mul_sum, sum_div]
    refine sum_congr rfl fun d hd => ?_
    have hdg := Nat.dvd_of_mem_divisors hd
    simp only [hH, Nat.div_div_self hdg hg.ne', map_div₀, adams_partsFactor_divideParts hn hdg,
      partsCumulant]
    ring
  by_cases hN : N ∣ 2
  · rw [mul_sum, sum_congr rfl fun d _ => mul_left_comm _ _ _]
    refine sum_moebius_sq_mul_adams_mem_rootRing hN _ H fun m hm N' _ hN' => ?_
    exact hb.sq_mul_mem _ (hdiv m hm).1 N' hN'
  refine mul_mem (pow_mem (genusVariable_mem_rootRing N) 2)
    (sum_moebius_adams_mem_rootRing hN hg _ H (fun m hm N' _ hN' h => ?_) fun m hm N' _ hN' h => ?_)
  · exact hb.mem_of_not_dvd _ (hdiv m hm).1 N' hN' (by rwa [(hdiv m hm).2.1])
  · obtain ⟨hne, hgcd, hcard⟩ := hdiv m hm
    have := hb.sub_mem_of_dvd _ hne N' hN' (by rwa [hgcd])
    rw [hcard, divideParts_divideParts (Nat.div_dvd_of_dvd hm)] at this
    simp only [hH]
    rwa [show g / (m / (N' / N'.gcd 2)) = g / m * (N' / N'.gcd 2) by
      obtain ⟨c, rfl⟩ := h
      obtain ⟨b, hb'⟩ := hm
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · simp [hb'] at hg
      rcases Nat.eq_zero_or_pos (N' / N'.gcd 2) with ho | ho
      · simp [hb', ho] at hg
      rw [hb', Nat.mul_div_cancel_left _ ho, Nat.mul_div_cancel_left _ (Nat.mul_pos ho hc),
        show N' / N'.gcd 2 * c * b = c * (b * (N' / N'.gcd 2)) by ring,
        Nat.mul_div_cancel_left _ hc]]

/-- **Regularity of `z² P_B`** in every local ring. -/
theorem genusVariable_sq_mul_bps_mem_rootRing {W f P : (Fin k → YoungDiagram) → AQField}
    (hWf : IsFreeEnergyFamily W f) (hP : IsBPSFamily f P) (hb : HasRootBounds W)
    {B : Fin k → YoungDiagram} (hB : B ≠ fun _ => ⊥) (N : ℕ) [NeZero N] :
    genusVariable ^ 2 * P B ∈ rootRing N := by
  rw [eq_sum_tupleExpansion_mul hP hB, mul_sum]
  refine sum_mem fun n hn => ?_
  rw [mul_left_comm]
  exact mul_mem ((rootRing N).algebraMap_mem _)
    (genusVariable_sq_mul_partitionFunction_mem_rootRing hWf hb
      (ne_zero_of_mem_monomialsOfSize hB hn) N)

/-- **Regularity of `z² P_B`** as the hypothesis of the criterion. -/
theorem isRegular_bps {W f P : (Fin k → YoungDiagram) → AQField}
    (hWf : IsFreeEnergyFamily W f) (hP : IsBPSFamily f P) (hb : HasRootBounds W)
    {B : Fin k → YoungDiagram} (hB : B ≠ fun _ => ⊥) {m : ℕ} (hm : 0 < m) :
    Criterion.IsRegular (P B * genusVariable ^ 2) m := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [mul_comm]
  exact (mem_rootRing_iff m).1 (genusVariable_sq_mul_bps_mem_rootRing hWf hP hb hB m)

end LMOV.Assembly
