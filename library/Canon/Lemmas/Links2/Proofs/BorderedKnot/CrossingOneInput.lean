import Canon.Lemmas.BorderedKnot.Duality.DD.CrossingRules
import Canon.Lemmas.BorderedKnot.Duality.DD.FastEq

/-!
# The operations of a positive crossing with one input, computed on lists

The kernel of Lean checks some identities of the bimodules of crossings by computing with lists: the
list of the weights of a pure element at the points of the line and the list that says which
exterior generators divide it.  `BorderedKnot.DDWindow.Kernel.oneInput` turns the lists of an input
into the lists of the outputs.  These are the outputs of the positive crossing.

## Main result

* `Published2.Links.BorderedKnot.positiveCrossing_op_singleton`: the operation with one input is the
  sum of the pure elements that are computed.
-/

namespace Published2.Links.BorderedKnot

open _root_.BorderedKnot DDWindow SliceAlgebra SliceState

variable {m k i : ℕ} {S : Finset ℕ}

/-- The weights of a pure element at the points `1, …, m`. -/
def weightList (a : PureElement m k S) : List ℕ :=
  (List.range m).map fun s => a.totalWeight (s + 1)

/-- For each of the points `1, …, m` whether its exterior generator divides a pure element. -/
def generatorList (a : PureElement m k S) : List Bool :=
  (List.range m).map fun s => decide (s + 1 ∈ a.gens)

/-- The lists of a pure element determine its weights and exterior generators. -/
theorem hasData_lists (a : PureElement m k S) :
    HasData 0 m a (weightList a) (generatorList a) := by
  constructor
  · funext t
    by_cases ht : 0 < t ∧ t ≤ 0 + m
    · rw [spreadWt, if_pos ht, weightList, Nat.sub_zero, wtAt_map_range _ (by omega) (by omega),
        Nat.sub_add_cancel (by omega)]
    · have h0 : t ∉ a.gens := fun h => ht (by
        have := Finset.mem_Icc.1 (Finset.mem_inter.1 (a.gens_subset h)).2
        omega)
      rw [spreadWt, if_neg ht, PureElement.totalWeight, a.support t (by omega), if_neg h0]
  · ext t
    rw [mem_spreadGens]
    constructor
    · intro h
      have := Finset.mem_Icc.1 (Finset.mem_inter.1 (a.gens_subset h)).2
      refine ⟨by omega, by omega, ?_⟩
      rw [generatorList, Nat.sub_zero, genAt_map_range _ (by omega) (by omega),
        Nat.sub_add_cancel (by omega)]
      exact decide_eq_true h
    · rintro ⟨h1, h2, h3⟩
      rw [generatorList, Nat.sub_zero, genAt_map_range _ (by omega) (by omega),
        Nat.sub_add_cancel (by omega)] at h3
      exact of_decide_eq_true h3

/-- The outputs that are computed from lists are pure elements. -/
theorem outValue_eq_sum {x y : IdemState m k} (h : SameOutside 0 m x.1 y.1)
    (l : List (List ℕ × List Bool)) :
    (outValue (o := 0) (w := m) x y S l : SliceAlgebra m k S) =
      (l.map fun r => pureOf x y (fun t => spreadWt 0 m r.1 t) (spreadGens 0 m r.2)).sum := by
  have key : ∀ r : List ℕ × List Bool,
      (∀ t, (if t ∈ spreadGens 0 m r.2 then 2 else 0) ≤ spreadWt 0 m r.1 t) →
      (pureOf x y (fun t => spreadWt 0 m r.1 t) (spreadGens 0 m r.2) : SliceAlgebra m k S) =
        place 0 m x y r.1 r.2 := fun r hr =>
    pureOf_eq _ _ _ _ _ fun t => by
      have := hr t
      split_ifs at * <;> omega
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    by_cases hp : isPure m (upAt 0 m S) (bitsAt 0 m x.1) (bitsAt 0 m y.1) r.1 r.2 = true
    · have hd := (place_ne_zero h (by omega) hp).1
      rw [key r fun t => ?_]
      · simp [outValue, hp]
      · have := hd.min_le t
        have := abs_nonneg (countFrom x.1 t - countFrom y.1 t)
        split_ifs at * <;> omega
    · have h0 : (pureOf x y (fun t => spreadWt 0 m r.1 t) (spreadGens 0 m r.2) :
          SliceAlgebra m k S) = 0 := by
        by_cases hJ : ∀ t, (if t ∈ spreadGens 0 m r.2 then 2 else 0) ≤ spreadWt 0 m r.1 t
        · rw [key r hJ, place_eq_zero_of_not_isPure h (by omega) hJ (Bool.eq_false_iff.2 hp)]
        · refine if_neg fun h' => hJ fun t => ?_
          have := h' t
          dsimp only at this
          split_ifs at * <;> omega
      rw [h0, zero_add]
      simp [outValue, hp]

/-- **The operation of a positive crossing with one input.** For every input `a` that fits the
generators `X` and `Y`, the coefficient of `Y` in the value at `X` and `a` is the sum of the pure
elements whose weights and exterior generators are in the list of `Kernel.oneInput`. -/
theorem positiveCrossing_op_singleton (X Y : CrossingState m k i) (a : PureElement m k S)
    (hl : a.left = X.upper) (hr : a.right = Y.upper) :
    (positiveCrossing m k S i).op X [a] Y =
      ((Kernel.oneInput m i X.corner Y.corner (weightList a) (generatorList a)).map fun r =>
        pureOf X.lower Y.lower (fun t => spreadWt 0 m r.1 t) (spreadGens 0 m r.2)).sum := by
  have hs : ∀ x y : IdemState m k, SameOutside 0 m x.1 y.1 := fun x y t ht =>
    iff_of_false (fun h => by have := x.le t h; omega) fun h => by have := y.le t h; omega
  have key : ∀ n, n = 0 + i → ∀ X Y : CrossingState m k n, crossingOne n X a Y =
      outValue (o := 0) (w := m) X.lower Y.lower _
        (oneInput m i X.corner Y.corner (weightList a) (generatorList a)) := by
    rintro _ rfl X Y
    have h := X.2.1
    exact crossingOne_eq S (by omega) (by omega) (by omega) X Y (hs _ _) (hasData_lists a)
  rw [Kernel.oneInput_eq, ← outValue_eq_sum (hs _ _), ← key i (Nat.zero_add i).symm]
  exact if_pos ⟨hl, hr⟩

end Published2.Links.BorderedKnot
