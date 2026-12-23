import Canon.Lemmas.Cluster.LineDiagram

/-!
# Two more walls in the plane

Next to the wall `Cluster.lineWall` of the line `x₁ = 0`, for the exchange matrix of type `A₂`: the
wall of the line `x₂ = 0`, whose crossing does not commute with that of the first line, and the wall
of the half-line `x₁ = 0`, `x₂ ≥ 0`, which does not fill its hyperplane.

## Main statements

* `Cluster.crossingComp_lineWall_secondLineWall_ne`: the crossings of the two lines do not commute.
* `Cluster.mem_halfLineWall_support`: the support of the half-line.
-/

namespace Cluster

open Matrix

/-- The second basis vector of `N`. -/
noncomputable def secondLineNormal : ↥(Finset.univ : Finset (Fin 2)) →₀ ℕ :=
  Finsupp.single ⟨1, Finset.mem_univ 1⟩ 1

/-- The covector of the second basis vector is `(0, 1)`. -/
theorem wallNormal_secondLineNormal : wallNormal secondLineNormal = ![0, 1] := by
  funext i
  have h := wallNormal_coe secondLineNormal ⟨i, Finset.mem_univ i⟩
  rw [show wallNormal secondLineNormal i = (secondLineNormal ⟨i, Finset.mem_univ i⟩ : ℤ) from h]
  fin_cases i
  · simp [secondLineNormal]
  · simp [secondLineNormal]

/-- The hyperplane of the second basis vector as a polyhedral cone without inequalities. -/
theorem wallHyperplane_secondLineNormal_eq :
    wallHyperplane secondLineNormal =
      {x : Fin 2 → ℝ | (Int.cast ∘ wallNormal secondLineNormal : Fin 2 → ℝ) ⬝ᵥ x = 0 ∧
        ∀ a ∈ (∅ : Finset (Fin 2 → ℝ)), 0 ≤ a ⬝ᵥ x} := by
  ext x
  simp [wallHyperplane, intPairing]

/-- The wall of the line `x₂ = 0` of the plane, with the wall function `1 + X`. -/
noncomputable def secondLineWall : Wall lineB ℚ where
  support := wallHyperplane secondLineNormal
  normal := secondLineNormal
  series := 1 + PowerSeries.X
  skew := by unfold lineB; decide
  injective := lineB_injective
  normal_primitive := by
    have h := Finset.gcd_dvd (f := secondLineNormal)
      (Finset.mem_univ (⟨1, Finset.mem_univ 1⟩ : ↥(Finset.univ : Finset (Fin 2))))
    rw [show secondLineNormal ⟨1, Finset.mem_univ 1⟩ = 1 from Finsupp.single_eq_same] at h
    exact Nat.dvd_one.1 h
  series_constantCoeff := by simp
  support_polyhedral := ⟨∅, by simp⟩
  support_dim := by
    rw [wallHyperplane_secondLineNormal_eq]
    refine finrank_span_polyhedralCone (fun h => ?_) ∅ (p := 0) (by simp) (by simp)
    have h1 := congrFun h 1
    rw [wallNormal_secondLineNormal] at h1
    simp at h1

/-- The wall of the half-line `x₁ = 0`, `x₂ ≥ 0` of the plane, with the wall function `1 + X`. -/
noncomputable def halfLineWall : Wall lineB ℚ where
  support := wallHyperplane lineNormal ∩ {x | 0 ≤ x 1}
  normal := lineNormal
  series := 1 + PowerSeries.X
  skew := lineWall.skew
  injective := lineWall.injective
  normal_primitive := lineWall.normal_primitive
  series_constantCoeff := lineWall.series_constantCoeff
  support_polyhedral := ⟨{![0, 1]}, by
    ext x
    simp [intPairing, dotProduct, Fin.sum_univ_two]⟩
  support_dim := by
    have h : wallHyperplane lineNormal ∩ {x | 0 ≤ x 1} =
        {x : Fin 2 → ℝ | (Int.cast ∘ wallNormal lineNormal : Fin 2 → ℝ) ⬝ᵥ x = 0 ∧
          ∀ a ∈ ({![0, 1]} : Finset (Fin 2 → ℝ)), 0 ≤ a ⬝ᵥ x} := by
      rw [wallHyperplane_lineNormal_eq]
      ext x
      simp [dotProduct, Fin.sum_univ_two]
    rw [h]
    refine finrank_span_polyhedralCone cast_wallNormal_lineNormal_ne_zero _ (p := ![0, 1]) ?_ ?_
    · rw [wallNormal_lineNormal]
      simp [dotProduct, Fin.sum_univ_two]
    · simp [dotProduct, Fin.sum_univ_two]

/-- A point lies on the half-line exactly when its first coordinate vanishes and its second one is
not negative. -/
theorem mem_halfLineWall_support (x : Fin 2 → ℝ) :
    x ∈ halfLineWall.support ↔ x 0 = 0 ∧ 0 ≤ x 1 := by
  change x ∈ wallHyperplane lineNormal ∧ 0 ≤ x 1 ↔ _
  rw [mem_wallHyperplane_lineNormal]

/-- The second basis vector is not zero. -/
theorem secondLineNormal_ne_zero : secondLineNormal ≠ 0 :=
  secondLineWall.normal_ne_zero'

/-- The height of `z ^ m` on the second line is the second coordinate of `m`. -/
theorem wallHeight_secondLineNormal (m : Fin 2 → ℤ) : wallHeight secondLineNormal m = m 1 := by
  unfold wallHeight
  rw [wallNormal_secondLineNormal]
  simp [dotProduct, Fin.sum_univ_two]

/-- The function of the second line, evaluated at the monomial of the wall, is a unit. -/
private theorem isUnit_secondLine :
    IsUnit (1 + MvPowerSeries.monomial secondLineNormal (1 : ℚ)) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, map_one,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_monomial,
    if_neg secondLineNormal_ne_zero.symm, add_zero]
  exact isUnit_one

/-- The second line fixes the monomial `z ^ (1, 0)`, which lies on it. -/
theorem secondLineWall_crossing_eq_one {σ : SignType} (hσ : σ ≠ 0) :
    secondLineWall.crossing 1 σ ![1, 0] = 1 := by
  have h := secondLineWall.crossing_one_of_series_eq rfl (U := isUnit_secondLine.unit)
    isUnit_secondLine.unit_spec hσ ![1, 0]
  have he : wallHeight secondLineWall.normal ![1, 0] = 0 := wallHeight_secondLineNormal _
  rw [he, mul_zero, zpow_zero] at h
  exact h

/-- Crossing the second line towards its negative side maps `z ^ (1, 1)` to
`z ^ (1, 1) * (1 + X)`. -/
theorem secondLineWall_crossing_neg_one :
    secondLineWall.crossing 1 (-1) ![1, 1] =
      1 + MvPowerSeries.monomial secondLineNormal (1 : ℚ) := by
  have h := secondLineWall.crossing_one_of_series_eq rfl (U := isUnit_secondLine.unit)
    isUnit_secondLine.unit_spec (σ := -1) (by decide) ![1, 1]
  have he : wallHeight secondLineWall.normal ![1, 1] = 1 := wallHeight_secondLineNormal _
  rw [he] at h
  simpa using h

/-- The coefficient at `ν = a + b` of a composite whose first map sends `z ^ m` to a binomial. -/
private theorem coeff_crossingComp_binomial {Θ₂ Θ₁ : (Fin 2 → ℤ) →
    MvPowerSeries (Finset.univ : Finset (Fin 2)) ℚ} {m : Fin 2 → ℤ}
    {a b ν : ↥(Finset.univ : Finset (Fin 2)) →₀ ℕ} (h₁ : Θ₁ m = 1 + MvPowerSeries.monomial a 1)
    (ha : a ≠ 0) (hν : a + b = ν) (h₀ : MvPowerSeries.coeff ν (Θ₂ m) = 0) :
    MvPowerSeries.coeff ν (crossingComp lineB Θ₂ Θ₁ m) =
      MvPowerSeries.coeff b (Θ₂ (m + wallExponent lineB a)) := by
  classical
  rw [coeff_crossingComp, h₁, Finset.sum_eq_single (a, b)]
  · rw [map_add, MvPowerSeries.coeff_one, if_neg ha, MvPowerSeries.coeff_monomial_same, zero_add,
      one_mul]
  · rintro ⟨c, d⟩ hcd hne
    rw [Finset.mem_antidiagonal] at hcd
    simp only at hcd ⊢
    rw [map_add, MvPowerSeries.coeff_one, MvPowerSeries.coeff_monomial]
    by_cases hc : c = 0
    · subst hc
      rw [zero_add] at hcd
      rw [hcd, wallExponent_zero, add_zero, h₀, mul_zero]
    · have hca : c ≠ a := by
        rintro rfl
        exact hne (Prod.ext rfl (add_left_cancel (hcd.trans hν.symm)))
      rw [if_neg hc, if_neg hca, add_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 hν) h

/-- The crossings of the two lines do not commute: the first line and then the second one maps
`z ^ (1, 0)` to a series with the coefficient `1` at `z ^ (0, 1)`, and in the other order the
coefficient is `0`. -/
theorem crossingComp_lineWall_secondLineWall_ne :
    crossingComp lineB (secondLineWall.crossing 1 (-1)) (lineWall.crossing 1 (-1)) ≠
      crossingComp lineB (lineWall.crossing 1 (-1)) (secondLineWall.crossing 1 (-1)) := by
  classical
  intro h
  have hν : lineNormal + secondLineNormal ≠ 0 := fun h0 => lineNormal_ne_zero (by
    ext i
    have := DFunLike.congr_fun h0 i
    rw [Finsupp.add_apply, Finsupp.zero_apply] at this
    rw [Finsupp.zero_apply]
    omega)
  have hν' : lineNormal + secondLineNormal ≠ lineNormal := fun h0 =>
    secondLineNormal_ne_zero (by simpa using h0)
  have hl : MvPowerSeries.coeff (lineNormal + secondLineNormal)
      (crossingComp lineB (secondLineWall.crossing 1 (-1)) (lineWall.crossing 1 (-1)) ![1, 0]) =
        1 := by
    have hm : ![1, 0] + wallExponent lineB lineNormal = ![1, 1] := by
      funext i
      fin_cases i <;>
        simp [wallExponent, lineB, lineNormal, Matrix.mulVec, dotProduct, Finsupp.single_apply]
    rw [coeff_crossingComp_binomial lineWall_crossing_neg_one lineNormal_ne_zero rfl, hm,
      secondLineWall_crossing_neg_one, map_add, MvPowerSeries.coeff_one,
      if_neg secondLineNormal_ne_zero, MvPowerSeries.coeff_monomial_same, zero_add]
    rw [secondLineWall_crossing_eq_one (by decide), MvPowerSeries.coeff_one, if_neg hν]
  have hr : MvPowerSeries.coeff (lineNormal + secondLineNormal)
      (crossingComp lineB (lineWall.crossing 1 (-1)) (secondLineWall.crossing 1 (-1)) ![1, 0]) =
        0 := by
    rw [coeff_crossingComp, secondLineWall_crossing_eq_one (by decide),
      Finset.sum_eq_single (0, lineNormal + secondLineNormal)]
    · rw [wallExponent_zero, add_zero, lineWall_crossing_neg_one, map_add, MvPowerSeries.coeff_one,
        MvPowerSeries.coeff_one, if_neg hν, MvPowerSeries.coeff_monomial, if_neg hν']
      simp
    · rintro ⟨c, d⟩ hcd hne
      rw [Finset.mem_antidiagonal] at hcd
      have hc : c ≠ 0 := by
        rintro rfl
        exact hne (Prod.ext rfl (by simpa using hcd))
      rw [MvPowerSeries.coeff_one, if_neg hc, zero_mul]
    · intro h
      exact absurd (Finset.mem_antidiagonal.2 (zero_add _)) h
  have key := congrArg (MvPowerSeries.coeff (lineNormal + secondLineNormal)) (congrFun h ![1, 0])
  rw [hl, hr] at key
  exact one_ne_zero key

end Cluster
