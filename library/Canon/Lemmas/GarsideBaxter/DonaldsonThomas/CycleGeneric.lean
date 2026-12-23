import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.CycleMutation
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.RunMap

/-!
# Solutions of the recurrence of the gaps at generic points

At a generic point the twist of an oriented cycle is not one and no ratio of its sums vanishes.
So a twisted periodic solution of the recurrence of the gaps vanishes nowhere, and the run along
the cycle multiplies the coordinates by the powers of the quotients of its neighbouring terms
given by the potentials.

## Main statements

* `GarsideBaxter.DonaldsonThomas.holdsGenerically_cycle`: the generic conditions.
* `GarsideBaxter.DonaldsonThomas.holdsGenerically_cycleRun`: the run in the terms of a solution.
* `GarsideBaxter.DonaldsonThomas.prod_zpow_cycleWeight`: the powers for the potential of a vertex
  of the cycle.
-/

open Cluster Finset MvPolynomial

namespace GarsideBaxter.DonaldsonThomas

section Powers

variable {K : Type*} [Field K] (Y : ℕ → K) {N : ℕ}

/-- The powers for the potential of a vertex of the cycle. -/
theorem prod_zpow_cycleWeight {p k : ℕ} (hp : p < N) (hk : cycleNext N p = k) :
    ∏ i ∈ range N, Y i ^ cycleWeight N k (cycleNext N i) = (Y p * Y k)⁻¹ := by
  have hk' : k < N := hk ▸ cycleNext_lt hp
  have key : ∀ l < N, ∏ i ∈ range N, Y i ^ (-(if cycleNext N i = cycleNext N l then 1 else 0) : ℤ)
      = (Y l)⁻¹ := fun l hl => by
    rw [prod_eq_single l]
    · simp
    · intro i hi hne
      have hi := mem_range.1 hi
      rw [if_neg, neg_zero, zpow_zero]
      intro h
      apply hne
      unfold cycleNext at h
      split_ifs at h <;> omega
    · simp [hl]
  rw [mul_inv, ← key p hp, ← key k hk', hk, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [cycleWeight, sub_eq_add_neg]
  split_ifs <;> simp [sq]

end Powers

variable {I : Type*} {v : ℕ → I} {N : ℕ}

/-- **At a generic point** the twist is not one and no ratio of the sums vanishes. -/
theorem holdsGenerically_cycle (v : ℕ → I) (hN : 0 < N) :
    HoldsGenerically fun _ _ _ x =>
      cycleTwist (x ∘ v) N ≠ 1 ∧ ∀ i : Fin N, cycleRatio (x ∘ v) N i ≠ 0 := by
  refine HoldsGenerically.and ⟨∏ l ∈ range N, X (v l) - 1, fun h => ?_, fun K _ _ x _ hq h => ?_⟩
    (HoldsGenerically.forall_finite fun i => ?_)
  · simpa [zero_pow, hN.ne'] using congrArg (aeval fun _ : I => (0 : ℚ)) h
  · rw [cycleTwist, Finset.prod_inv_distrib, inv_eq_one] at h
    exact hq (by simpa [sub_eq_zero, map_prod] using h)
  · obtain ⟨q, A, B, hpos, hval⟩ := isPositiveRational_cycleRatio v i.2
    refine ⟨q, fun h => ?_, fun K _ _ x _ hq => ?_⟩
    · have := (hpos (fun _ => 1) fun _ => one_pos).1
      simp [h] at this
    · obtain ⟨hA, hB, e⟩ := hval K x hq
      exact e.trans_ne (div_ne_zero hA hB)

variable [DecidableEq I] [Finite I] {ε : Matrix I I ℤ} {n : ℕ}

/-- **The run along a cycle at a generic point**, in the terms of a twisted periodic solution of
the recurrence of the gaps. -/
theorem holdsGenerically_cycleRun (h : IsMutationCycle ε v (n + 2)) {d : I → ℕ → ℤ}
    (hd : ∀ j, IsCycleWeight ε v (n + 2) j (d j)) :
    HoldsGenerically fun K _ _ x => ∀ (a : K) (r : ℕ → K), r 0 ≠ r 1 →
      (∀ i, i + 1 < n + 2 → r i - r (i + 1) = x (v (i + 1)) * (r (i + 1) - r (i + 2))) →
      r (n + 1) - r (n + 2) = a * (x (v 0) * (r 0 - r 1)) → r (n + 2) = a * r 0 →
      a ≠ 1 ∧ (∀ i ≤ n + 2, r i ≠ 0) ∧
        ∀ j, xMutationRun ε (cycleRun v n) x (Equiv.swap (v 0) (v 1) j) =
          x j * ∏ i ∈ range (n + 2), (r i / r (i + 1)) ^ d j (cycleNext (n + 2) i) := by
  have hrun : HoldsGenerically fun _ _ _ x => ∀ j,
      xMutationRun ε (cycleRun v n) x (Equiv.swap (v 0) (v 1) j) =
        x j * ∏ i ∈ range (n + 2), cycleRatio (x ∘ v) (n + 2) i ^ d j (cycleNext (n + 2) i) :=
    HoldsGenerically.forall_finite fun j => by
      obtain ⟨q, hq, hval⟩ := exists_xMutationRun_cycleRun h (hd j)
      exact ⟨q, hq, fun K _ _ x _ hqx => hval K x hqx⟩
  refine ((holdsGenerically_cycle v (show 0 < n + 2 by omega)).and hrun).mono ?_
  rintro K _ _ x hx ⟨⟨ht, hne⟩, hj⟩ a r h01 hrec hfirst hper
  have hy : ∀ i < n + 2, (x ∘ v) i ≠ 0 := fun i _ => hx _
  have ha : a ≠ 1 := by
    rwa [← cycleTwist_eq_of_recurrence hy h01 hrec hfirst (by omega)]
  have hY : ∀ i < n + 2, cycleRatio (x ∘ v) (n + 2) i = r i / r (i + 1) := fun i hi =>
    cycleRatio_eq_of_recurrence ha hy h01 hrec hfirst hper hi
  refine ⟨ha, fun i hi => ?_, fun j => (hj j).trans ?_⟩
  · rcases Nat.lt_or_ge i (n + 2) with hi | hi'
    · exact (div_ne_zero_iff.1 (hY i hi ▸ hne ⟨i, hi⟩)).1
    · obtain rfl : i = n + 1 + 1 := by omega
      exact (div_ne_zero_iff.1 (hY (n + 1) (by omega) ▸ hne ⟨n + 1, by omega⟩)).2
  · refine congrArg (x j * ·) (prod_congr rfl fun i hi => ?_)
    rw [hY i (mem_range.1 hi)]

end GarsideBaxter.DonaldsonThomas
