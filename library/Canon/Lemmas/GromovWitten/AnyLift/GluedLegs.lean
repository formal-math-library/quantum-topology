import Canon.Lemmas.GromovWitten.AnyLift.TwoLegs
import Canon.Lemmas.TopologicalVertex.Gluing.Diagrams

/-!
# Two vertices glued along their first legs

At the two ends of a line with the normal bundle `O(-1) ⊕ O(-1)` the weights of a torus that fixes
the volume form are `w` and `-w`.  Summed over the partitions `μ` of the degree, the product of the
vertex with the parts `μ` and `B` on its first two legs and of the vertex at the other end with `μ`
and `B'` is a sum over diagrams, in which the weights enter through the framing of `B` and `B'`
alone.

## Main results

* `GromovWitten.AnyLift.sum_hodgeAmplitude_mul`: the sum over the partitions.
-/

noncomputable section

open Finset MvPolynomial SymmetricFunction TopologicalVertex TopologicalVertex.Continuation
open TopologicalVertex.HodgeSide (hodgeAmplitude)
open Homfly.TorusKnot (halfPow halfPow_add halfPow_zero)
open GromovWitten.ToricTriangulation (diagramsOfCard mem_diagramsOfCard)

namespace GromovWitten.AnyLift

variable {K : Type*} [Field K] [Algebra ℚ K] {w : Fin 3 → K}

/-- The parts of a cycle type are positive. -/
theorem pos_of_mem_cycleParts {μ : ℕ →₀ ℕ} {a : ℕ} (ha : a ∈ cycleParts μ) : 0 < a := by
  obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 ha
  exact b.succ_pos

/-- The vertex with a cycle type on its first leg. -/
theorem hodgeAmplitude_cycleParts (hw : ∀ i, w i ≠ 0) (hs : w 0 + w 1 + w 2 = 0)
    (hirr : ∀ r : ℚ, w 1 / w 0 ≠ r) {d : ℕ} {μ : ℕ →₀ ℕ} (hμ : μ ∈ cycleTypes d) {B : Multiset ℕ}
    (hB : ∀ b ∈ B, 0 < b) :
    hodgeAmplitude w ((cycleParts μ).map (Prod.mk 0) + B.map (Prod.mk 1)) =
      HahnSeries.C (legSign B) * ∑ ν ∈ diagramsOfCard d, algebraMap ℚ _ (symmetricCharacter ν μ) *
        (halfPow ((ν.kappa : K) * (1 + w 1 / w 0)) *
          specializePowerSum (pointValues ⊥) (schur ℚ ν.transpose) *
            markValue (w 0 / w 1) ν B) := by
  rw [hodgeAmplitude_two_legs hw hs hirr (fun _ => pos_of_mem_cycleParts) hB,
    powerProduct_cycleParts, Finsupp.sum_of_support_subset _ (s := diagramsOfCard d)
      (fun ν hν => ?_) _ fun _ _ => by rw [zero_mul, zero_mul]]
  · refine congrArg _ (sum_congr rfl fun ν _ => ?_)
    rw [repr_monomial_one]
    ring
  · rw [mem_diagramsOfCard, ← mem_cycleTypes.1 hμ]
    refine (weight_eq_card_of_coeff_ne_zero (A := ν) (μ := μ) fun h0 => ?_).symm
    rw [Finsupp.mem_support_iff, repr_monomial_one, symmetricCharacter, h0, mul_zero,
      map_zero] at hν
    exact hν rfl

/-- **Two vertices glued along their first legs**, at weights with sum zero. -/
theorem sum_hodgeAmplitude_mul (hw : ∀ i, w i ≠ 0) (hs : w 0 + w 1 + w 2 = 0)
    (hirr : ∀ r : ℚ, w 1 / w 0 ≠ r) (d : ℕ) {B B' : Multiset ℕ} (hB : ∀ b ∈ B, 0 < b)
    (hB' : ∀ b ∈ B', 0 < b) :
    ∑ μ ∈ cycleTypes d, algebraMap ℚ _ ((-1 : ℚ) ^ partCount μ / cycleTypeCentralizer μ) *
        (hodgeAmplitude w ((cycleParts μ).map (Prod.mk 0) + B.map (Prod.mk 1)) *
          hodgeAmplitude (-w) ((cycleParts μ).map (Prod.mk 0) + B'.map (Prod.mk 1))) =
      HahnSeries.C (legSign B * legSign B') * ((-1) ^ d * ∑ ν ∈ diagramsOfCard d,
        specializePowerSum (pointValues ⊥) (schur ℚ ν.transpose) *
          specializePowerSum (pointValues ⊥) (schur ℚ ν) *
            (markValue (w 0 / w 1) ν B * markValue (w 0 / w 1) ν.transpose B')) := by
  classical
  set X : YoungDiagram → LaurentSeries K := fun ν => halfPow ((ν.kappa : K) * (1 + w 1 / w 0)) *
    specializePowerSum (pointValues ⊥) (schur ℚ ν.transpose) * markValue (w 0 / w 1) ν B with hX
  set Y : YoungDiagram → LaurentSeries K := fun ν => halfPow ((ν.kappa : K) * (1 + w 1 / w 0)) *
    specializePowerSum (pointValues ⊥) (schur ℚ ν.transpose) * markValue (w 0 / w 1) ν B' with hY
  have e1 : ∀ μ ∈ cycleTypes d, algebraMap ℚ _ ((-1 : ℚ) ^ partCount μ / cycleTypeCentralizer μ) *
        (hodgeAmplitude w ((cycleParts μ).map (Prod.mk 0) + B.map (Prod.mk 1)) *
          hodgeAmplitude (-w) ((cycleParts μ).map (Prod.mk 0) + B'.map (Prod.mk 1))) =
      ∑ ν ∈ diagramsOfCard d, ∑ ν' ∈ diagramsOfCard d, algebraMap ℚ _
        ((-1 : ℚ) ^ partCount μ / cycleTypeCentralizer μ *
          (symmetricCharacter ν μ * symmetricCharacter ν' μ)) *
          (HahnSeries.C (legSign B * legSign B') * (X ν * Y ν')) := fun μ hμ => by
    rw [hodgeAmplitude_cycleParts hw hs hirr hμ hB, hodgeAmplitude_cycleParts (w := -w)
      (fun i => neg_ne_zero.2 (hw i)) (by simp only [Pi.neg_apply]; linear_combination -hs)
      (fun r => by simpa using hirr r) hμ hB']
    simp only [Pi.neg_apply, neg_div_neg_eq]
    rw [mul_mul_mul_comm, sum_mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun ν _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun ν' _ => ?_
    simp only [hX, hY, map_mul]
    ring
  rw [sum_congr rfl e1, sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun ν hν => ?_
  obtain rfl := mem_diagramsOfCard.1 hν
  rw [sum_comm]
  simp only [← sum_mul, ← map_sum, sum_neg_one_pow_symmetricCharacter_mul,
    apply_ite (algebraMap ℚ _), map_zero, ite_mul, zero_mul]
  rw [sum_ite_eq', if_pos (mem_diagramsOfCard.2 (card_map _))]
  have hk : halfPow ((ν.kappa : K) * (1 + w 1 / w 0)) *
      halfPow ((ν.transpose.kappa : K) * (1 + w 1 / w 0)) = 1 := by
    rw [← halfPow_add, ← add_mul, show (ν.kappa : K) + ν.transpose.kappa = 0 by
      rw [kappa_eq, kappa_eq, YoungDiagram.transpose_transpose]
      push_cast
      ring, zero_mul, halfPow_zero]
  simp only [hX, hY, YoungDiagram.transpose_transpose, map_pow, map_neg, map_one]
  linear_combination (HahnSeries.C (legSign B * legSign B') * (-1) ^ ν.card *
    specializePowerSum (pointValues ⊥) (schur ℚ ν.transpose) *
      specializePowerSum (pointValues ⊥) (schur ℚ ν) * markValue (w 0 / w 1) ν B *
        markValue (w 0 / w 1) ν.transpose B') * hk

end GromovWitten.AnyLift
