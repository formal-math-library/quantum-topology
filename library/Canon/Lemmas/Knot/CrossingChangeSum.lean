/-
Crossing changes in a disjoint union of two manifolds.
-/
import Canon.Lemmas.Knot.CrossingChangeSkeinModule
import Canon.Lemmas.Knot.SumLinks

/-!
# Crossing changes in a disjoint union of two manifolds

A crossing change of a link of a disjoint union `M ⊕ M'` does not move a component from one
summand to the other: the two links agree outside the ball of the crossing, and the ball lies in
one summand.  So the number of components in `M'` is a linear map on the skein module of
crossing changes of `M ⊕ M'`, and two links with the same number of components can have
different classes in that module.

## Main results

* `Knot.IsCrossingChange.isRight_eq`: a crossing change keeps every component in its summand.
* `Knot.CrossingChangeSkeinModule.exists_rightCount`: the number of components in `M'`, as a
  linear map on the skein module of `M ⊕ M'`.
-/

open scoped Manifold ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] {n : ℕ}

/-- **A crossing change keeps every component in its summand.**  Two links of a disjoint union
that differ by a crossing change agree outside the ball of the crossing, and the ball lies in
one summand. -/
theorem IsCrossingChange.isRight_eq {Lp Lm : Link I (M ⊕ M') n} (h : IsCrossingChange Lp Lm)
    (k : Fin n) : (Lp k 0).isRight = (Lm k 0).isRight := by
  obtain ⟨φ, hφ, -, -, ⟨i, j, a, b, c, d, -, -, hi, hj⟩, hcar, hout⟩ := h
  have hconst : ∀ p q : EuclideanSpace ℝ (Fin 3), (φ p).isRight = (φ q).isRight := fun p q =>
    PreconnectedSpace.constant inferInstance (continuous_isRight.comp hφ.continuous)
  by_cases hk : Lp k 0 ∈ φ '' Skein.standardBall
  · have hmem : Lp k 0 ∈ Lp.carrier ∩ φ '' Skein.standardBall :=
      ⟨Lp.apply_mem_carrier k 0, hk⟩
    rw [hcar] at hmem
    obtain ⟨p, hp, hpk⟩ := hmem
    obtain ⟨t, ht, rfl | rfl⟩ := exists_arc_of_mem_crossingArcs hp
    · obtain ⟨rfl, N, hN⟩ := Lp.injective ((hi t ht).1.trans hpk)
      have e1 : a + c * t = 0 + N * (2 * Real.pi) := by linarith
      have e2 : Lm i 0 = Lm i (a + c * t) := by
        rw [e1]
        exact ((Lm.periodic i).int_mul N 0).symm
      rw [e2, (hi t ht).2, ← hpk]
      exact hconst _ _
    · obtain ⟨rfl, N, hN⟩ := Lp.injective ((hj t ht).1.trans hpk)
      have e1 : b + d * t = 0 + N * (2 * Real.pi) := by linarith
      have e2 : Lm j 0 = Lm j (b + d * t) := by
        rw [e1]
        exact ((Lm.periodic j).int_mul N 0).symm
      rw [e2, (hj t ht).2, ← hpk]
      exact hconst _ _
  · rw [hout k 0 hk]

/-- Two links of a disjoint union that differ by a crossing change have the same number of
components in the second summand. -/
theorem IsCrossingChange.card_filter_isRight_eq {Lp Lm : Link I (M ⊕ M') n}
    (h : IsCrossingChange Lp Lm) :
    (Finset.univ.filter fun i => (Lp i 0).isRight = true).card =
      (Finset.univ.filter fun i => (Lm i 0).isRight = true).card := by
  refine congrArg Finset.card (Finset.filter_congr fun k _ => ?_)
  rw [h.isRight_eq k]

/-- **The number of components in the second summand**: a linear map of the skein module of
crossing changes of a disjoint union `M ⊕ M'` to the free module on the natural numbers, which
sends the class of every link to the generator numbered by the number of its components that lie
in `M'`. -/
theorem CrossingChangeSkeinModule.exists_rightCount (R : Type*) [CommRing R] :
    ∃ F : CrossingChangeSkeinModule I (M ⊕ M') R →ₗ[R] (ℕ →₀ R),
      ∀ (n : ℕ) (K : Link I (M ⊕ M') n),
        F (CrossingChangeSkeinModule.mk R K) =
          Finsupp.single (Finset.univ.filter fun i => (K i 0).isRight = true).card 1 :=
  CrossingChangeSkeinModule.exists_lift R
    (fun n (K : Link I (M ⊕ M') n) =>
      Finsupp.single (Finset.univ.filter fun i => (K i 0).isRight = true).card (1 : R))
    (fun _ _ _ h => by rw [h.card_filter_isRight_eq]) fun _ _ _ h => by
      rw [h.card_filter_isRight_eq]

end Knot
