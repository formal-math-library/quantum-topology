/-
The coefficients of a crossing on the quantum exterior algebra as sums over the ladders.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuantumValue.LadderSum
import Canon.Lemmas.QuantumGroup.ExteriorWebs.LadderEntries

/-!
# The coefficients of a crossing

The crossing of two strands on the quantum exterior algebra has the sums over the ladders of
Murakami, Ohtsuki and Yamada as coefficients, up to signs and a power of the parameter.

* `GlFoam.coord_crossing`: the coefficients.
-/

namespace GlFoam

open Finset QuantumGroup QuantumGroup.ExteriorWebs TensorProduct

variable {N : ℕ} {A B C E S : Finset (Fin N)}

/-- The two exponents of a ladder agree. -/
theorem ladderExponent_eq (hC : C.card = B.card) (hS : S ∈ lowerRungs A B C E) :
    ladderExponent A B C S = ExteriorWebs.ladderExponent A B C S := by
  obtain ⟨hSB, hCS, -⟩ := mem_filter.1 hS
  obtain ⟨hSB, hSA⟩ := subset_sdiff.1 (mem_powerset.1 hSB)
  have h1 := cross_add_cross (disjoint_sdiff (s := S) (t := B))
  have h2 := cross_add_cross (disjoint_sdiff (s := C) (t := A ∪ S))
  have h3 := card_le_card hSB
  have h4 := card_le_card hCS
  rw [card_union_of_disjoint hSA.symm] at h4
  rw [card_sdiff_of_subset hSB] at h1
  rw [card_sdiff_of_subset hCS, card_union_of_disjoint hSA.symm] at h2
  rw [ladderExponent, ExteriorWebs.ladderExponent, card_sdiff_of_subset hSB]
  zify [h3, h4] at h1 h2 ⊢
  rw [hC] at h2
  linear_combination h1 + h2

/-- **The coefficients of a crossing are the sums over the ladders**, up to signs and a power of the
parameter. -/
theorem coord_crossing {K : Type*} [Field K] (v : Kˣ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hC : C.card = B.card) : coord C E (crossing v ε A.card B.card (bas A ⊗ₜ bas B)) =
      (-1 : K) ^ (min A.card B.card + (cross A B + cross C E)) *
        ((v ^ (ε * if A.card = B.card then (A.card : ℤ) * (N - A.card + 1) else 0) : Kˣ) : K) *
          ladderSum v ε A B C E := by
  rw [ExteriorWebs.coord_crossing v ε hC, ladderSum, mul_sum, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [ladderExponent_eq hC hS]
  obtain ⟨hSB, hCS, -⟩ := mem_filter.1 hS
  obtain ⟨hSB, hSA⟩ := subset_sdiff.1 (mem_powerset.1 hSB)
  have h3 := card_le_card hSB
  have h4 := card_le_card hCS
  rw [card_union_of_disjoint hSA.symm, hC] at h4
  have hm : min A.card B.card = (B \ S).card + (S.card - (B.card - A.card)) := by
    rw [card_sdiff_of_subset hSB]
    omega
  have hs (m : ℕ) : signPow v (ε * m) = (-1) ^ m * ((v ^ (ε * m) : Kˣ) : K) := by
    have h : Odd ε := by rcases hε with rfl | rfl <;> decide
    rw [signPow, zpow_mul, h.neg_zpow, zpow_mul, zpow_natCast, zpow_natCast,
      Units.val_pow_eq_pow_val, Units.val_neg, neg_pow, Units.val_pow_eq_pow_val]
  have hc : (if A.card = B.card then (A.card : ℤ) * (N - A.card + 1) else 0) -
      (if A.card = B.card then (A.card : ℤ) * (N - A.card) else -(min A.card B.card : ℕ)) =
        (min A.card B.card : ℕ) := by
    split_ifs with h
    · rw [h, min_self]
      ring
    · ring
  generalize (if A.card = B.card then (A.card : ℤ) * (N - A.card + 1) else 0) = c at hc ⊢
  generalize (if A.card = B.card then (A.card : ℤ) * (N - A.card) else
    -(min A.card B.card : ℕ)) = c' at hc ⊢
  rw [hm] at hc ⊢
  generalize (B \ S).card = m at hc ⊢
  generalize S.card - (B.card - A.card) = r at hc ⊢
  have hv : ((v ^ (ε * c) : Kˣ) : K) *
      ((v ^ (-ε * (c' + r) + ExteriorWebs.ladderExponent A B C S) : Kˣ) : K) =
        ((v ^ (ε * m) : Kˣ) : K) * ((v ^ ExteriorWebs.ladderExponent A B C S : Kˣ) : K) := by
    rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    congr 2
    push_cast at hc
    linear_combination ε * hc
  have h1 : ((-1 : K) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [hs, pow_add _ (m + r), pow_add _ m r]
  linear_combination -((-1 : K) ^ m * (-1) ^ (cross A B + cross C E) * (-1) ^ r * (-1) ^ r) * hv -
    (-1 : K) ^ m * (-1) ^ (cross A B + cross C E) * ((v ^ (ε * m) : Kˣ) : K) *
      ((v ^ ExteriorWebs.ladderExponent A B C S : Kˣ) : K) * h1

end GlFoam
