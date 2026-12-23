import Canon.Lemmas.BorderedKnot.Duality.DD.WordDegrees

/-!
# The Maslov grading of a pure element from lists of its data

`BorderedKnot.DDWindow.maslovData` computes a number from lists of directions, doubled weights and
exterior generators. It is the official Maslov grading `BorderedKnot.PureElement.maslov`, for all
pure elements and for every window that contains their data.

## Main results

* `Published2.Links.BorderedKnot.maslovData_eq`
* `Published2.Links.BorderedKnot.maslovData_eq_of_window`
-/

namespace Published2.Links.BorderedKnot

open _root_.BorderedKnot _root_.BorderedKnot.DDWindow

variable {m k : ℕ} {S : Finset ℕ}

/-- The number `maslovData` of the directions, the doubled weights and the exterior generators at
the points in a window, from `o + 1` to `o + w`, is the Maslov grading of every pure element that
has no weight and no exterior generator outside the window. -/
theorem maslovData_eq_of_window {o w : ℕ} (hw : o + w ≤ m) (p : PureElement m k S)
    (hp : ∀ t, p.totalWeight t ≠ 0 → o < t ∧ t ≤ o + w) :
    maslovData w (upAt o w S) ((List.range w).map fun s => p.totalWeight (o + s + 1))
      ((List.range w).map fun s => decide (o + s + 1 ∈ p.gens)) = p.maslov := by
  refine (maslov_eq_maslovData hw (funext fun t => ?_) (Finset.ext fun t => ?_)).symm
  · rw [spreadWt]
    split_ifs with h
    · rw [wtAt_map_range _ (by omega) (by omega), show o + (t - o - 1) + 1 = t by omega]
    · exact not_not.1 fun h' => h (hp t h')
  · rw [mem_spreadGens, ← and_assoc]
    constructor
    · intro h
      have ht := hp t (by simp [PureElement.totalWeight, h])
      refine ⟨ht, ?_⟩
      rw [genAt_map_range _ (by omega) (by omega), show o + (t - o - 1) + 1 = t by omega]
      exact decide_eq_true h
    · rintro ⟨ht, h⟩
      rw [genAt_map_range _ (by omega) (by omega), show o + (t - o - 1) + 1 = t by omega] at h
      exact of_decide_eq_true h

/-- For every pure element of the algebra `B(m, k, S)` the number `maslovData` of the directions,
the doubled weights and the exterior generators at the points `1, …, m` is its Maslov grading. -/
theorem maslovData_eq (p : PureElement m k S) :
    maslovData m ((List.range m).map fun s => decide (s + 1 ∈ S))
      ((List.range m).map fun s => p.totalWeight (s + 1))
      ((List.range m).map fun s => decide (s + 1 ∈ p.gens)) = p.maslov := by
  have := maslovData_eq_of_window (o := 0) (w := m) (by omega) p fun t ht => ?_
  · simpa [upAt] using this
  · by_contra h
    have hm : t ∉ Finset.Icc 1 m := fun e => h (by rw [Finset.mem_Icc] at e; omega)
    refine ht ?_
    rw [PureElement.totalWeight, p.support t (by rw [Finset.mem_Icc] at hm; omega), if_neg fun e =>
      hm (Finset.mem_inter.1 (p.gens_subset e)).2]

end Published2.Links.BorderedKnot
