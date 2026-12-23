import Canon.Lemmas.Jacobi.ConvInverse
import Canon.Lemmas.Jacobi.FeetTangle

/-!
# The convolution inverse of a functional on chord diagrams

The connected components of a chord diagram, read as a closed diagram, are its chords. So the
parts of the chord diagram of a configuration of chords are the chord diagrams of the
subconfigurations, and the inverse for the convolution product of a functional `W` on the space
of closed diagrams takes on it the value that the inverse of the power series of an invariant
with symbol `W` predicts: the sum, over the sequences of sets of chords that split the
configuration, of the products of the values of `ε - W` on the chord diagrams of these sets.

## Main results

* `Jacobi.convInverse_ofChordDiagram_ofEndpoints`: the value of the convolution inverse on the
  chord diagram of a configuration of chords on one circle.
-/

noncomputable section

namespace Jacobi

open ChordDiagram TangleDiagram

variable {R : Type*} [CommRing R]

/-- The diagram of the feet of `m` chords has `2 m` legs and no trivalent vertex. -/
private theorem card_feetTangle {m : ℕ} (e : Fin m → Bool → Fin 1 × ℝ) :
    Fintype.card ((feetTangle e).V ⊕ (feetTangle e).L) = 2 * m := by
  change Fintype.card (Fin 0 ⊕ Fin m × Bool) = 2 * m
  simp [mul_comm]

/-- The part sums of `ε - W` on the diagram of the feet of a configuration of chords: the
colourings that are constant along the edges are the colourings of the chords. -/
private theorem partSum_augSub_feetTangle (W : ClosedSpace R →ₗ[R] R) {m : ℕ}
    (e : Fin m → Bool → Fin 1 × ℝ)
    (hinj : Function.Injective fun x : Fin m × Bool => (e x.1 x.2).2) (k : ℕ) :
    partSum (augSub W) k (feetTangle e) =
      ∑ c : Fin m → Fin k, ∏ i : Fin k,
        ((if (Finset.univ.filter fun l => c l = i).card = 0 then 1 else 0) -
          W (TangleSpace.of R _ (ofChordDiagram (ofEndpoints
            (subEndpoints e (Finset.univ.filter fun l => c l = i)))))) := by
  classical
  have key : ∀ (c : (feetTangle e).V ⊕ (feetTangle e).L → Fin k),
      (if h : (feetTangle e).IsNodeColoring c then
        ∏ i, augSub W ((feetTangle e).part c h i) else 0) =
      if (feetTangle e).IsNodeColoring c then ∏ i : Fin k,
        ((if (Finset.univ.filter fun l : Fin m => c (Sum.inr (l, false)) = i).card = 0
            then 1 else 0) -
          W (TangleSpace.of R _ (ofChordDiagram (ofEndpoints (subEndpoints e
            (Finset.univ.filter fun l : Fin m => c (Sum.inr (l, false)) = i)))))) else 0 := by
    intro c
    split_ifs with h
    · refine Finset.prod_congr rfl fun i _ => ?_
      unfold augSub
      rw [of_part_feetTangle R e hinj c h i]
      congr 1
      exact if_congr (card_part_feetTangle_eq_zero_iff e c h i) rfl rfl
    · rfl
  unfold partSum
  rw [Finset.sum_congr rfl fun c _ => key c, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun c l => c (Sum.inr (l, false)))
    (fun c a => Sum.elim (fun v : Fin 0 => v.elim0) (fun x : Fin m × Bool => c x.1) a)
    (fun _ _ => Finset.mem_univ _) (fun c _ => ?_) (fun c hc => ?_) (fun _ _ => rfl)
    (fun _ _ => rfl)
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (isNodeColoring_feetTangle_iff e _).2 fun _ => rfl⟩
  · have hc' := (isNodeColoring_feetTangle_iff e c).1 (Finset.mem_filter.1 hc).2
    funext a
    rcases a with v | ⟨l, b⟩
    · exact Fin.elim0 v
    · cases b
      · rfl
      · exact (hc' l).symm

/-- **The convolution inverse on chord diagrams.** Let `W` be a linear functional on the space
of closed diagrams with value `1` on the empty diagram, and `e` a configuration of `m` chords on
one circle whose `2 m` feet have different coordinates. On the chord diagram of `e` the inverse
of `W` for the convolution product is the sum, over `j ≤ m` and over the colourings `c` of the
chords with `j` colours, of the products over the colours `i` of the values of `ε - W` on the
chord diagram of the chords of colour `i`. -/
theorem convInverse_ofChordDiagram_ofEndpoints (W : ClosedSpace R →ₗ[R] R)
    (hW : ∀ D : TangleDiagram Unit, Fintype.card D.V + Fintype.card D.L = 0 →
      W (TangleSpace.of R _ D) = 1)
    {m : ℕ} (e : Fin m → Bool → Fin 1 × ℝ)
    (hinj : Function.Injective fun x : Fin m × Bool => (e x.1 x.2).2) :
    convInverse W (TangleSpace.of R _ (ofChordDiagram (ChordDiagram.ofEndpoints e))) =
      ∑ j ∈ Finset.range (m + 1), ∑ c : Fin m → Fin j, ∏ i : Fin j,
        ((if (Finset.univ.filter fun l => c l = i).card = 0 then 1 else 0) -
          W (TangleSpace.of R _ (ofChordDiagram (ChordDiagram.ofEndpoints
            (ChordDiagram.subEndpoints e (Finset.univ.filter fun l => c l = i)))))) := by
  rw [ofChordDiagram_ofEndpoints, convInverse_of]
  unfold partSeries
  rw [card_feetTangle, Finset.sum_congr rfl fun k _ => partSum_augSub_feetTangle W e hinj k]
  refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_).symm
  have hmk : m < k := by
    rw [Finset.mem_range] at hk
    omega
  refine Finset.sum_eq_zero fun c _ => ?_
  -- a colouring of `m` chords with more than `m` colours misses a colour
  obtain ⟨i, hi⟩ : ∃ i, ∀ l, c l ≠ i := by
    by_contra hs
    push Not at hs
    have hle := Fintype.card_le_of_surjective c hs
    rw [Fintype.card_fin, Fintype.card_fin] at hle
    omega
  have hcard : (Finset.univ.filter fun l => c l = i).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun l _ => hi l
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [if_pos hcard, ofChordDiagram_ofEndpoints, hW, sub_self]
  change Fintype.card (Fin 0) + Fintype.card (Fin (Finset.card _) × Bool) = 0
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hcard, zero_mul, add_zero]

end Jacobi
