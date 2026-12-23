/-
Thin rational Khovanov homology is determined by the Jones polynomial and the linking numbers.
-/
import Canon.Lemmas.Khovanov.ReducedEuler
import Canon.Lemmas.Lee.LinkingHeights
import Canon.Lemmas.Lee.ThinDiagonals

/-!
# Lee's theorem on rational homology supported on two diagonals

Let the rational Khovanov homology of an oriented diagram live on the diagonals
`j - 2 * i = a - 1` and `a + 1`, with dimensions `A i` and `B i`.  The Jones polynomial gives
`B i - A (i + 1)` and the degrees of Lee's generators, hence the linking numbers, give
`A i - B (i + 1)`.  Since only finitely many dimensions are nonzero, both are determined.

## Main result

* `KhovanovB.finrank_homology_congr_of_twoDiagonals`.
-/

open scoped Manifold

namespace KhovanovB

open Diagram LaurentPolynomial Module

variable {D : PD}

/-- On two diagonals, the coefficient of `q ^ (2 * i + a + 1)` of the Euler characteristic is the
dimension on the upper diagonal in degree `i` less that on the lower one in degree `i + 1`, up to
the sign of `i`. -/
theorem negOnePow_mul_finrank_homology_sub (p : D.Edge) (hD : D.IsPlanar) (o : D.Orientation)
    {a : ℤ} (h : ∀ i j : ℤ, j - 2 * i ≠ a - 1 → j - 2 * i ≠ a + 1 →
      Subsingleton (homology ℚ D o i j)) (i : ℤ) :
    (i.negOnePow : ℤ) * ((finrank ℚ (homology ℚ D o i (2 * i + a + 1)) : ℤ) -
        finrank ℚ (homology ℚ D o (i + 1) (2 * i + a + 1))) =
      ((T 1 + T (-1)) * eval₂ C (-(isUnit_T (R := ℤ) 1).unit) (LinkPoly.jones D o)).coeff
        (2 * i + a + 1) := by
  classical
  rw [← finsum_negOnePow_finrank_homology_eq_jones ℚ hD o (numComponentsB_pos_of_edge p),
    PoincareSeries.coeff_finsum_smul_T (fun k : ℤ × ℤ =>
      (k.1.negOnePow : ℤ) * (finrank ℚ (homology ℚ D o k.1 k.2) : ℤ)) ?_,
    finsum_eq_sum_of_support_subset (s := {i, i + 1}) _ ?_,
    Finset.sum_pair (by omega : i ≠ i + 1)]
  · simp only [Int.negOnePow_succ, Units.val_neg]
    ring
  · intro i' hi'
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra hne
    have := h i' (2 * i + a + 1) (by omega) (by omega)
    exact hi' (by simp [finrank_zero_of_subsingleton])
  · refine (finite_support_finrank_homology ℚ o).subset fun k hk => ?_
    simp only [Function.mem_support, ne_eq] at hk ⊢
    intro h0
    exact hk (by rw [h0, Nat.cast_zero, mul_zero])

/-- On two diagonals, twice the dimension on the lower diagonal in degree `i` less that on the
upper one in degree `i + 1` is the difference of the numbers of Lee's generators in these two
degrees. -/
theorem two_mul_finrank_homology_sub (p : D.Edge) (hD : D.IsPlanar) (o : D.Orientation)
    {a : ℤ} (h : ∀ i j : ℤ, j - 2 * i ≠ a - 1 → j - 2 * i ≠ a + 1 →
      Subsingleton (homology ℚ D o i j)) (i : ℤ) :
    2 * ((finrank ℚ (homology ℚ D o i (2 * i + a - 1)) : ℤ) -
        finrank ℚ (homology ℚ D o (i + 1) (2 * (i + 1) + a + 1))) =
      (Nat.card {x : {x : EnhancedState D // x.IsAlternating} //
          x.1.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) = i} : ℤ) -
        Nat.card {x : {x : EnhancedState D // x.IsAlternating} //
          x.1.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) = i + 1} := by
  have hb : ∀ k l : ℤ,
      l - 2 * k ≠ a - ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) - 1 →
      l - 2 * k ≠ a - ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) + 1 →
      Subsingleton (bracketHomology ℚ D k l) := fun k l h1 h2 => by
    have := h (k - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))
      (l + (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card) (by omega) (by omega)
    obtain ⟨hsub⟩ : Nonempty (Subsingleton (bracketHomology ℚ D k l)) := by
      unfold homology at this
      refine ⟨?_⟩
      convert this using 2 <;> ring
    exact hsub
  have key := two_mul_finrank_sub_eq_card_sub hD p hb
    (i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))
  have hcard : ∀ i : ℤ, Nat.card {x : {x : EnhancedState D // x.IsAlternating} //
      x.1.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) = i} =
      Nat.card {x : {x : EnhancedState D // x.IsAlternating} //
        x.1.height = i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)} := fun i =>
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by omega)
  rw [hcard i, hcard (i + 1), finrank_homology ℚ o, finrank_homology ℚ o,
    show i + 1 + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) =
      i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) + 1 by ring, ← key,
    finrank_bracketHomology_congr ℚ rfl (by ring :
      2 * i + a - 1 + (-((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card) =
        2 * (i + (Finset.univ.filter fun c => D.sign o c = -1).card) +
          (a - (Finset.univ.filter fun c => D.sign o c = 1).card) - 1),
    finrank_bracketHomology_congr ℚ rfl (by ring :
      2 * (i + 1) + a + 1 + (-((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card) =
        2 * (i + (Finset.univ.filter fun c => D.sign o c = -1).card + 1) +
          (a - (Finset.univ.filter fun c => D.sign o c = 1).card) + 1)]

/-- **Lee's theorem on two diagonals.**  Let two oriented planar diagrams with arcs have rational
Khovanov homology on the diagonals `j - 2 * i = a - 1` and `a + 1`, the same Jones polynomial,
and be diagrams of links with as many sublinks of each linking number with the complement.
Then their rational Khovanov homologies have the same dimensions. -/
theorem finrank_homology_congr_of_twoDiagonals {D' : PD} (p : D.Edge) (p' : D'.Edge)
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) {o : D.Orientation} {o' : D'.Orientation} {k k' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k'}
    (hL : D.IsDiagramOf o L) (hL' : D'.IsDiagramOf o' L')
    (hlk : ∀ c : ℤ, Nat.card {S : Finset (Fin k) // ∑ u ∈ S, ∑ v ∈ Sᶜ, L.linkingNumber u v = c} =
      Nat.card {S : Finset (Fin k') // ∑ u ∈ S, ∑ v ∈ Sᶜ, L'.linkingNumber u v = c})
    (hV : LinkPoly.jones D o = LinkPoly.jones D' o') {a : ℤ}
    (h : ∀ i j : ℤ, j - 2 * i ≠ a - 1 → j - 2 * i ≠ a + 1 → Subsingleton (homology ℚ D o i j))
    (h' : ∀ i j : ℤ, j - 2 * i ≠ a - 1 → j - 2 * i ≠ a + 1 →
      Subsingleton (homology ℚ D' o' i j)) (i j : ℤ) :
    finrank ℚ (homology ℚ D o i j) = finrank ℚ (homology ℚ D' o' i j) := by
  let A : ℤ → ℤ := fun i => (finrank ℚ (homology ℚ D o i (2 * i + a - 1)) : ℤ) -
    finrank ℚ (homology ℚ D' o' i (2 * i + a - 1))
  let B : ℤ → ℤ := fun i => (finrank ℚ (homology ℚ D o i (2 * i + a + 1)) : ℤ) -
    finrank ℚ (homology ℚ D' o' i (2 * i + a + 1))
  have hBA : ∀ i, B i = A (i + 1) := fun i => by
    have e1 := negOnePow_mul_finrank_homology_sub p hD o h i
    rw [hV, ← negOnePow_mul_finrank_homology_sub p' hD' o' h' i] at e1
    have e2 := mul_left_cancel₀ (Units.ne_zero _) e1
    simp only [A, B]
    rw [show 2 * (i + 1) + a - 1 = 2 * i + a + 1 by ring]
    omega
  have hAB : ∀ i, A i = B (i + 1) := fun i => by
    have e1 := two_mul_finrank_homology_sub p hD o h i
    rw [card_alternating_height_congr hD hD' hL hL' hlk i,
      card_alternating_height_congr hD hD' hL hL' hlk (i + 1),
      ← two_mul_finrank_homology_sub p' hD' o' h' i] at e1
    simp only [A, B]
    omega
  have hA : ∀ i, A i = 0 := by
    have hper : ∀ (m : ℕ) (i : ℤ), A (i + 2 * m) = A i := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro i
        rw [show i + 2 * ((m + 1 : ℕ) : ℤ) = i + 2 * m + 1 + 1 by push_cast; ring, ← hBA, ← hAB]
        exact ih i
    intro i
    obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, (D.numCrossings : ℤ) < i + 2 * m ∧
        (D'.numCrossings : ℤ) < i + 2 * m :=
      ⟨D.numCrossings + D'.numCrossings + i.natAbs + 1, by omega, by omega⟩
    rw [← hper m i]
    have := subsingleton_homology_of_gt ℚ D o (2 * (i + 2 * m) + a - 1) hm1
    have := subsingleton_homology_of_gt ℚ D' o' (2 * (i + 2 * m) + a - 1) hm2
    simp [A, finrank_zero_of_subsingleton]
  by_cases h1 : j - 2 * i = a - 1
  · obtain rfl : j = 2 * i + a - 1 := by omega
    have := hA i
    simp only [A] at this
    omega
  by_cases h2 : j - 2 * i = a + 1
  · obtain rfl : j = 2 * i + a + 1 := by omega
    have := hBA i
    rw [hA] at this
    simp only [B] at this
    omega
  have := h i j h1 h2
  have := h' i j h1 h2
  rw [finrank_zero_of_subsingleton, finrank_zero_of_subsingleton]

end KhovanovB
