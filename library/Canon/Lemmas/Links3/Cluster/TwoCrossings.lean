import Canon.Lemmas.Cluster.LineDiagram
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TwoExchangeable.Diagram

/-!
# A path that crosses two walls

In the scattering diagram of type `A₂`, with the two coordinate axes and one ray as its walls, the
straight path from `(1, 2)` to `(-2, -1)` crosses the two axes and does not meet the ray.

## Main statements

* `Published3.Cluster.isCrossingList_twoCrossings`: the list of the crossings.
* `Published3.Cluster.coeff_pathOrderedProduct_twoCrossings`: a coefficient of the composite.
* `Published3.Cluster.coeff_pathOrderedProduct_twoCrossings_swap`: the other order of the crossings.
-/

namespace Published3.Cluster

open _root_.Cluster GarsideBaxter

section Composite

open TwoExchangeable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {e f : ex}

omit [Fintype ι] [DecidableEq ι] in
/-- The image of a monomial of height `1` under a crossing has the coefficient `1` in degree `1`. -/
theorem crossingCoeff_one_one (v : ℚˣ) : crossingCoeff v 1 1 = 1 := by
  have h := crossingCoeff_add_one v 0 1
  rwa [crossingCoeff_zero_left, if_neg one_ne_zero, crossingCoeff_zero_left, if_pos (by norm_num),
    mul_zero, zero_add, mul_one, sub_zero, sub_self, zpow_zero, zero_add] at h

/-- The composite of the crossings of two different initial walls, towards their negative sides, in
terms of the coefficients of the two crossings. -/
theorem coeff_crossingComp_lineWall (h : IsArrow B e f) {i j : ex} (hij : i ≠ j) (v : ℚˣ)
    (m : ι → ℤ) : MvPowerSeries.coeff (Finsupp.single i 1 + Finsupp.single j 1)
        (crossingComp B ((TwoExchangeable.lineWall h j).crossing v (-1))
          ((TwoExchangeable.lineWall h i).crossing v (-1)) m) =
      crossingCoeff v (m i) 1 * crossingCoeff v (m j + B j i) 1 := by
  set ν : ex →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1 with hν
  have hsi : ∀ r : ℕ, r • (TwoExchangeable.lineWall h i).normal = Finsupp.single i r := fun r => by
    simp [TwoExchangeable.lineWall]
  have hsj : ∀ r : ℕ, r • (TwoExchangeable.lineWall h j).normal = Finsupp.single j r := fun r => by
    simp [TwoExchangeable.lineWall]
  have hsub : ν - 1 • (TwoExchangeable.lineWall h j).normal =
      1 • (TwoExchangeable.lineWall h i).normal := by
    rw [hsi, hsj, hν, add_tsub_cancel_right]
  rw [coeff_crossingComp_crossing_left, Finset.sum_eq_single 1]
  · rw [hsub, (TwoExchangeable.lineWall h i).coeff_crossing_nsmul_of_series rfl,
      (TwoExchangeable.lineWall h j).coeff_crossing_nsmul_of_series rfl]
    congr 1
    · rw [show (TwoExchangeable.lineWall h i).normal = Finsupp.single i 1 from rfl,
        wallHeight_single]
      simp
    · rw [hsi, show (TwoExchangeable.lineWall h j).normal = Finsupp.single j 1 from rfl,
        wallHeight_single, Pi.add_apply]
      simp [wallExponent, Matrix.mulVec, dotProduct, Finsupp.single_apply]
  · intro r hr hne
    rw [(TwoExchangeable.lineWall h i).coeff_crossing_eq_zero v _ m, zero_mul]
    intro s hs
    refine hne ?_
    have h1 : r ≤ 1 := by simpa [hsj, hν, hij, hij.symm] using (Finset.mem_filter.1 hr).2 j
    have h2 := DFunLike.congr_fun hs j
    simp [hsi, hsj, hν, hij.symm] at h2
    omega
  · intro hnot
    refine absurd (Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩) hnot
    · simp [hν]
    · rw [hsj, hν]
      exact le_add_self

end Composite

/-- The matrix `(0, -1; 1, 0)` has one arrow between its two indices. -/
theorem isArrow_lineB :
    TwoExchangeable.IsArrow lineB ⟨0, Finset.mem_univ 0⟩ ⟨1, Finset.mem_univ 1⟩ where
  cover := by decide
  ne := by decide
  skew := by decide
  apply_eq_one := by decide
  injective := lineB_injective

/-- The straight path from `(1, 2)` to `(-2, -1)`. -/
noncomputable def twoCrossings (t : ℝ) : Fin 2 → ℝ :=
  ![1, 2] + t • ![-3, -3]

/-- The path crosses the first axis at the time `1 / 3` and the second at the time `2 / 3`. -/
theorem isCrossingList_twoCrossings {N : ℕ} (hN : 0 < N) :
    (TwoExchangeable.diagram isArrow_lineB).IsCrossingList twoCrossings N
      [(1 / 3, TwoExchangeable.lineWall isArrow_lineB ⟨0, Finset.mem_univ 0⟩),
        (2 / 3, TwoExchangeable.lineWall isArrow_lineB ⟨1, Finset.mem_univ 1⟩)] := by
  have h0 : ∀ t, twoCrossings t 0 = 1 - 3 * t := fun t => by simp [twoCrossings]; ring
  have h1 : ∀ t, twoCrossings t 1 = 2 - 3 * t := fun t => by simp [twoCrossings]; ring
  refine ⟨?_, ?_, fun x => ?_⟩
  · rw [List.nodup_cons, List.mem_singleton, Prod.mk.injEq]
    exact ⟨fun h => by norm_num at h, List.nodup_singleton _⟩
  · rw [List.pairwise_pair]
    norm_num
  rw [List.mem_cons, List.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · refine ⟨by norm_num, by norm_num, Or.inl rfl,
        TwoExchangeable.nontrivialAt_lineWall isArrow_lineB _ hN, ?_⟩
      rw [Set.mem_preimage, TwoExchangeable.mem_lineWall_support, h0]
      norm_num
    · refine ⟨by norm_num, by norm_num, Or.inr (Or.inl rfl),
        TwoExchangeable.nontrivialAt_lineWall isArrow_lineB _ hN, ?_⟩
      rw [Set.mem_preimage, TwoExchangeable.mem_lineWall_support, h1]
      norm_num
  · obtain ⟨t, W⟩ := x
    rintro ⟨-, -, hW | hW | hW, -, hs⟩
    · subst hW
      rw [Set.mem_preimage, TwoExchangeable.mem_lineWall_support, h0] at hs
      exact Or.inl (Prod.ext (by simp only; linarith) rfl)
    · subst hW
      rw [Set.mem_preimage, TwoExchangeable.mem_lineWall_support, h1] at hs
      exact Or.inr (Prod.ext (by simp only; linarith) rfl)
    · subst hW
      rw [Set.mem_preimage, TwoExchangeable.mem_rayWall_support, h0, h1] at hs
      linarith [hs.1, hs.2]

/-- The path crosses each axis towards its negative side. -/
theorem sign_deriv_twoCrossings (i : (Finset.univ : Finset (Fin 2))) (t : ℝ) :
    SignType.sign (intPairing (wallNormal (TwoExchangeable.lineWall isArrow_lineB i).normal)
      (deriv twoCrossings t)) = -1 := by
  have hd : deriv twoCrossings t = ![-3, -3] := (hasDerivAt_add_smul _ _ t).deriv
  rw [show (TwoExchangeable.lineWall isArrow_lineB i).normal = Finsupp.single i 1 from rfl,
    intPairing_wallNormal_single, sign_eq_neg_one_iff, hd]
  obtain ⟨i, -⟩ := i
  fin_cases i <;> simp

/-- Crossing the first axis and then the second maps `z ^ (1, 0)` to a series with the term
`z ^ (0, 1)`. -/
theorem coeff_pathOrderedProduct_twoCrossings (v : ℚˣ) :
    MvPowerSeries.coeff (Finsupp.single ⟨0, Finset.mem_univ 0⟩ 1 +
        Finsupp.single ⟨1, Finset.mem_univ 1⟩ 1) (pathOrderedProduct v twoCrossings
      [(1 / 3, TwoExchangeable.lineWall isArrow_lineB ⟨0, Finset.mem_univ 0⟩),
        (2 / 3, TwoExchangeable.lineWall isArrow_lineB ⟨1, Finset.mem_univ 1⟩)] ![1, 0]) = 1 := by
  rw [pathOrderedProduct_cons, pathOrderedProduct_cons, pathOrderedProduct_nil,
    crossingComp_one_left, sign_deriv_twoCrossings, sign_deriv_twoCrossings,
    coeff_crossingComp_lineWall isArrow_lineB (by decide)]
  exact (congrArg₂ (· * ·) (crossingCoeff_one_one v) (crossingCoeff_one_one v)).trans (mul_one 1)

/-- Crossing the second axis and then the first maps `z ^ (1, 0)` to a series without the term
`z ^ (0, 1)`. -/
theorem coeff_pathOrderedProduct_twoCrossings_swap (v : ℚˣ) :
    MvPowerSeries.coeff (Finsupp.single ⟨0, Finset.mem_univ 0⟩ 1 +
        Finsupp.single ⟨1, Finset.mem_univ 1⟩ 1) (pathOrderedProduct v twoCrossings
      [(2 / 3, TwoExchangeable.lineWall isArrow_lineB ⟨1, Finset.mem_univ 1⟩),
        (1 / 3, TwoExchangeable.lineWall isArrow_lineB ⟨0, Finset.mem_univ 0⟩)] ![1, 0]) = 0 := by
  rw [pathOrderedProduct_cons, pathOrderedProduct_cons, pathOrderedProduct_nil,
    crossingComp_one_left, sign_deriv_twoCrossings, sign_deriv_twoCrossings, add_comm,
    coeff_crossingComp_lineWall isArrow_lineB (by decide)]
  refine mul_eq_zero_of_left ?_ _
  exact (crossingCoeff_zero_left v 1).trans (if_neg one_ne_zero)

end Published3.Cluster
