/-
A class of low weight of the grid complex of the left-handed trefoil with all variables one.
-/
import Canon.Lemmas.Grid.UnitQuotient
import Canon.Lemmas.Grid.RectSum
import Canon.Lemmas.Grid.TrefoilFive
import Canon.Lemmas.Grid.TotalAlexander

/-!
# The weight of a class of the trefoil diagram with all variables one

With all variables equal to one the differential of a grid state is the sum of the ends of the
empty rectangles that leave it.  For `Grid.Diagram.trefoilFive`, a diagram of the left-handed
trefoil, ten grid states of weight at most `-t / 2` for `t` in `[0, 1]` add up to a cycle; one of
them is the end of an even number of empty rectangles from every state, so that the coefficient
at it vanishes on boundaries and the cycle does not bound.

## Main results

* `Grid.Diagram.unitDiff_univ_single_apply`: the differential on a state.
* `Grid.Diagram.trefoilFive_hasClassBelowLevel`: the class of weight at most `-t / 2`.

This file contains lemmas and auxiliary definitions for them only.
-/

open MvPolynomial Finset

namespace Grid.Diagram

variable {n : ℕ}

/-- With all variables equal to one, the coefficient of `y` in the differential of the state `x`
is the number modulo two of the empty rectangles from `x` to `y`. -/
theorem unitDiff_univ_single_apply (G : Diagram n) (x y : Equiv.Perm (Fin n)) :
    G.unitDiff univ (Finsupp.single x 1) y =
      C (∑ a, ∑ b, if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
        x * Equiv.swap a b = y then (1 : ZMod 2) else 0) := by
  classical
  rw [← EmptyRectB.sum_filter_src x (fun r => r.tgt = y) (fun _ => (1 : ZMod 2))
    (fun a b => x * Equiv.swap a b = y) (fun _ _ => 1) (fun _ _ _ _ => Iff.rfl)
    (fun _ _ _ _ => rfl), map_sum, unitDiff, LinearMap.restrictScalars_apply, coeffsMap,
    Finsupp.linearCombination_single, one_smul, Finsupp.mapRange_apply, differential,
    Finsupp.linearCombination_single, one_smul, Finsupp.finsetSum_apply, map_sum,
    ← Finset.filter_filter, Finset.sum_filter (fun r : EmptyRectB n => r.tgt = y)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finsupp.single_apply]
  split_ifs <;> simp [setOne]

/-- If every state is joined to `y` by an even number of empty rectangles, the coefficient at `y`
vanishes on the boundaries of the complex with all variables equal to one. -/
theorem unitDiff_univ_apply_eq_zero (G : Diagram n) (y : Equiv.Perm (Fin n))
    (h : ∀ x : Equiv.Perm (Fin n),
      (∑ a, ∑ b, if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
        x * Equiv.swap a b = y then (1 : ZMod 2) else 0) = 0) (v : UnitChains n univ) :
    G.unitDiff univ v y = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.zero_apply]
  | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, add_zero]
  | single x r =>
    have hx := G.unitDiff_univ_single_apply x y
    rw [h x, map_zero] at hx
    rw [unitDiff, LinearMap.restrictScalars_apply] at hx ⊢
    rw [show Finsupp.single x r = r • Finsupp.single x (1 : _) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, Finsupp.smul_apply, hx, smul_zero]

/-- The ten grid states of the cycle of low weight of `Grid.Diagram.trefoilFive`. -/
def trefoilFiveUnitStates : Fin 10 → Equiv.Perm (Fin 5) :=
  ![⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩,
    ⟨![1, 2, 4, 0, 3], ![3, 0, 1, 4, 2], by decide, by decide⟩,
    ⟨![1, 3, 0, 4, 2], ![2, 0, 4, 1, 3], by decide, by decide⟩,
    ⟨![1, 4, 0, 2, 3], ![2, 0, 3, 4, 1], by decide, by decide⟩,
    ⟨![2, 0, 3, 4, 1], ![1, 4, 0, 2, 3], by decide, by decide⟩,
    ⟨![2, 0, 4, 1, 3], ![1, 3, 0, 4, 2], by decide, by decide⟩,
    ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩,
    ⟨![3, 0, 1, 4, 2], ![1, 2, 4, 0, 3], by decide, by decide⟩,
    ⟨![3, 4, 0, 1, 2], ![2, 3, 4, 0, 1], by decide, by decide⟩,
    ⟨![4, 0, 1, 2, 3], ![1, 2, 3, 4, 0], by decide, by decide⟩]

set_option maxRecDepth 100000 in
/-- The ten states have an even number of empty rectangles to every state. -/
theorem trefoilFiveUnitStates_cycle (y : Equiv.Perm (Fin 5)) :
    (∑ k, ∑ a, ∑ b, if a ≠ b ∧
      (∀ i, InOpenArc a b i → ¬ InOpenArc (trefoilFiveUnitStates k a) (trefoilFiveUnitStates k b)
        (trefoilFiveUnitStates k i)) ∧ trefoilFiveUnitStates k * Equiv.swap a b = y
      then (1 : ZMod 2) else 0) = 0 := by
  revert y
  decide +kernel

set_option maxRecDepth 100000 in
/-- Every state has an even number of empty rectangles to the first of the ten states. -/
theorem trefoilFiveUnitStates_dual (x : Equiv.Perm (Fin 5)) :
    (∑ a, ∑ b, if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
      x * Equiv.swap a b = trefoilFiveUnitStates 0 then (1 : ZMod 2) else 0) = 0 := by
  revert x
  decide +kernel

set_option maxRecDepth 100000 in
/-- The ten states are distinct from the first, and their weights at `t = 0` and `t = 1` are at
most `0` and `-1 / 2`. -/
theorem trefoilFiveUnitStates_table (k : Fin 10) :
    (trefoilFiveUnitStates k = trefoilFiveUnitStates 0 ↔ k = 0) ∧
      0 ≤ trefoilFiveMaslov (trefoilFiveUnitStates k) ∧
      trefoilFiveAlexander (trefoilFiveUnitStates k) + 1 ≤
        trefoilFiveMaslov (trefoilFiveUnitStates k) := by
  revert k
  decide +kernel

/-- The total Alexander function of `Grid.Diagram.trefoilFive` is given by its table. -/
theorem trefoilFive_totalAlexander (x : Equiv.Perm (Fin 5)) :
    trefoilFive.totalAlexander x = trefoilFiveAlexander x := by
  rw [totalAlexander, Finset.sum_congr rfl fun c _ => trefoilFive_alexander x c,
    Finset.sum_const, Finset.card_univ, trefoilFive_card_component, one_smul, Int.floor_intCast]

/-- **A class of the trefoil diagram of weight at most `-t / 2`.** -/
theorem trefoilFive_hasClassBelowLevel {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Homology.HasClassBelowLevel (trefoilFive.unitDiff univ) (trefoilFive.weightLevel t univ)
      (-t / 2) := by
  classical
  refine ⟨∑ k, Finsupp.single (trefoilFiveUnitStates k) 1, sum_mem fun k _ => ?_, ?_, ?_⟩
  · intro x a ha
    rw [Finsupp.single_apply] at ha
    split_ifs at ha with hx
    · subst hx
      obtain ⟨-, h0, h1⟩ := trefoilFiveUnitStates_table k
      have h0' : (0 : ℝ) ≤ trefoilFiveMaslov (trefoilFiveUnitStates k) := by exact_mod_cast h0
      have h1' : (trefoilFiveAlexander (trefoilFiveUnitStates k) : ℝ) + 1 ≤
          trefoilFiveMaslov (trefoilFiveUnitStates k) := by exact_mod_cast h1
      have : ∀ i : {i : Fin 5 // i ∉ (univ : Finset (Fin 5))}, False := fun i =>
        i.2 (Finset.mem_univ _)
      rw [unitWeight, trefoilFive_totalAlexander, trefoilFive_maslov,
        Finset.sum_eq_zero fun i _ => (this i).elim, mul_zero, add_zero]
      have h2 := mul_le_mul_of_nonneg_left h1' ht.1
      have h3 := mul_nonneg (sub_nonneg.2 ht.2) h0'
      linarith
    · simp at ha
  · refine Finsupp.ext fun y => ?_
    rw [map_sum, Finsupp.finsetSum_apply, Finsupp.zero_apply]
    simp only [unitDiff_univ_single_apply]
    rw [← map_sum, trefoilFiveUnitStates_cycle, map_zero]
  · rintro ⟨v, hv⟩
    have h := unitDiff_univ_apply_eq_zero trefoilFive (trefoilFiveUnitStates 0)
      trefoilFiveUnitStates_dual v
    rw [hv, Finsupp.finsetSum_apply, Finset.sum_eq_single 0 (fun k _ hk => by
        rw [Finsupp.single_eq_of_ne fun e => hk ((trefoilFiveUnitStates_table k).1.1 e.symm)])
      (fun hk => absurd (Finset.mem_univ _) hk), Finsupp.single_eq_same] at h
    exact one_ne_zero h

end Grid.Diagram
