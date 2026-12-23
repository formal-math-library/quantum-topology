/-
A linear functional that separates the limit of `Z(K, K_ε)` from the framed Kontsevich integral.
-/
import Canon.Lemmas.FurtherNotions.FramedIntegral.ConcentricDegreeTwo
import Canon.Lemmas.ChordDiagram.ReducedSmall
import Canon.Lemmas.Kontsevich.FramedReduced
import Canon.Lemmas.Kontsevich.SlabTerms

/-!
# The framed integral of the round unknot and its concentric copies

For the round unknot `K` with the radial framing the preliminary integrals `Z(K, K_ε)` do not tend
to `Z(K) exp (w Θ / 2)`: a linear functional on chord diagrams is zero on the term of degree two of
the latter, for every number `w`, and at most a fixed negative number on the terms of degree two of
all the former.

* `FurtherNotions.Concentric.exists_functional`: the functional.
-/

noncomputable section

namespace FurtherNotions.Concentric

open Kontsevich ChordDiagram

/-- Modulo the diagrams with an isolated chord the term of degree two of `Z(K, K_ε)` is the multiple
of the diagram of two crossing chords by its coefficient. -/
theorem toReduced_term_two (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (ε : ℝ) :
    Space.toReduced ℂ 1 (preliminaryFramedIntegral.term K ε 2) =
      preliminaryFramedIntegral.coefficient K ε 2 cross • ReducedSpace.of ℂ cross := by
  have h := ReducedSpace.finsum_order_two (preliminaryFramedIntegral.coefficient K ε 2)
  have h1 : preliminaryFramedIntegral.term K ε 2 = ∑ D ∈ (OnCircles.finite_order 1 2).toFinset,
      preliminaryFramedIntegral.coefficient K ε 2 D • Space.of ℂ D :=
    finsum_mem_eq_finite_toFinset_sum _ _
  have h2 : (∑ᶠ (D : OnCircles 1) (_ : D.order = 2),
      preliminaryFramedIntegral.coefficient K ε 2 D • ReducedSpace.of ℂ D) =
      ∑ D ∈ (OnCircles.finite_order 1 2).toFinset,
        preliminaryFramedIntegral.coefficient K ε 2 D • ReducedSpace.of ℂ D :=
    finsum_mem_eq_finite_toFinset_sum _ _
  refine Eq.trans ?_ h
  rw [h1, h2, map_sum]
  exact Finset.sum_congr rfl fun D _ => by rw [map_smul, Space.toReduced_of]

/-- **A functional that separates the limit from the formula.** There is a linear functional on the
chord diagrams modulo the four-term relations whose value at the term of degree two of `Z(K, K_ε)`,
for the round unknot `K` with the radial framing, has real part at most `-1 / (6400 π²)` for every
`0 < ε ≤ 1`, and whose value at the term of degree two of `Z(K) exp (w Θ / 2)` is zero for every
number `w`. -/
theorem exists_functional : ∃ φ : Space ℂ 1 →ₗ[ℂ] ℂ,
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (φ (preliminaryFramedIntegral radialRound ε 2)).re ≤ -(1 / (6400 * Real.pi ^ 2))) ∧
    ∀ w : Fin 1 → ℤ, φ (framedIntegral roundUnknot w 2) = 0 := by
  obtain ⟨ψ, hψ, -⟩ := ReducedSpace.exists_functional_cross (R := ℂ)
  refine ⟨ψ ∘ₗ Space.toReduced ℂ 1, fun ε h0 h1 => ?_, fun w => ?_⟩
  · change (ψ (Space.toReduced ℂ 1 (preliminaryFramedIntegral.term radialRound ε 2))).re ≤ _
    rw [toReduced_term_two, map_smul]
    change (_ • ψ (ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] _))).re ≤ _
    rw [hψ, smul_eq_mul, mul_one]
    exact re_coefficient_cross_le h0 h1
  · have h := congrFun (toReduced_framedIntegral roundUnknot w) 2
    have h' := congrArg Subtype.val h
    rw [Space.Completed.toReduced_apply, Invariance.integral_roundUnknot, Completed.one_apply,
      if_neg two_ne_zero] at h'
    rw [LinearMap.comp_apply, h', map_zero]

end FurtherNotions.Concentric
