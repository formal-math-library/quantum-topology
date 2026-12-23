/-
The differential over power series in U of a graded complex is a rescaled folded one.
-/
import Canon.Lemmas.HeegaardFloer.FoldedInfinity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.LaurentSeries

/-!
# The rank over Laurent series of a graded differential

For counts that lower a grading `M` by one, the multiplicity between two generators is fixed by
their degrees.  So over the Laurent series in `U` the differential of `CF⁻` is the folded one
with rows and columns rescaled by powers of `U`, and the two have the same rank.

## Main definitions

* `FloerTheory.InfinityTriangle.seriesMatrix`: the matrix over power series of counts.
* `FloerTheory.InfinityTriangle.foldedMatrix`: that of the folded differential.

## Main results

* `FloerTheory.InfinityTriangle.seriesMatrix_mul_self`: it squares to zero when the folded one does.
* `FloerTheory.InfinityTriangle.rank_seriesMatrix`: its rank is that of the folded differential.
-/

open FloerAnalysis.GradedTower Matrix Module
open scoped PowerSeries LaurentSeries

noncomputable section

namespace FloerTheory.InfinityTriangle

variable {K : Type*} [Field K] {G G' : Type*}

/-- The matrix over power series of counts: the coefficient of `U ^ n` in the entry `(y, x)` is
the count from `x` to `y` of multiplicity `n`. -/
def seriesMatrix (c : G → G' → ℤ → K) : Matrix G' G K⟦X⟧ :=
  Matrix.of fun y x => PowerSeries.mk fun n : ℕ => c x y n

/-- The matrix of the folded differential. -/
def foldedMatrix (c : G → G' → ℤ → K) : Matrix G' G K :=
  Matrix.of fun y x => ∑ᶠ n, c x y n

variable {c : G → G → ℤ → K} {M : G → ℤ}

/-- A graded count has one multiplicity: twice it is `M y - M x + 1`. -/
theorem seriesMatrix_apply (H : IsGradedBy c M) (hpos : ∀ x y n, n < 0 → c x y n = 0) (x y : G) :
    seriesMatrix c y x =
      PowerSeries.C (foldedMatrix c y x) * PowerSeries.X ^ ((1 - M x + M y) / 2).toNat := by
  have hn : ∀ n, c x y n ≠ 0 → n = (1 - M x + M y) / 2 := fun n h => by
    have := H.degree_eq x y n h
    omega
  have hsum : foldedMatrix c y x = c x y ((1 - M x + M y) / 2) :=
    finsum_eq_single _ _ fun n h => by_contra fun h' => h (hn n h')
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_C_mul_X_pow, hsum, seriesMatrix, Matrix.of_apply, PowerSeries.coeff_mk]
  split_ifs with h
  · by_cases hneg : (1 - M x + M y) / 2 < 0
    · rw [hpos x y _ hneg]
      exact by_contra fun h' => by have := hn _ h'; omega
    · congr 1
      omega
  · exact by_contra fun h' => h (by have := hn _ h'; omega)

/-- A folded count that is not zero has the parity and the sign of its multiplicity. -/
theorem degree_of_foldedMatrix_ne_zero (H : IsGradedBy c M) (hpos : ∀ x y n, n < 0 → c x y n = 0)
    {x y : G} (h : foldedMatrix c y x ≠ 0) : ∃ n : ℤ, 0 ≤ n ∧ 2 * n = 1 - M x + M y := by
  obtain ⟨n, hn⟩ : ∃ n, c x y n ≠ 0 := by
    by_contra h'
    push Not at h'
    exact h (by simp [foldedMatrix, h'])
  exact ⟨n, not_lt.1 fun h' => hn (hpos x y n h'), by have := H.degree_eq x y n hn; omega⟩

variable [Fintype G]

/-- The folded matrix is the matrix of the folded differential. -/
theorem toLin_foldedMatrix [DecidableEq G] :
    Matrix.toLin Finsupp.basisSingleOne Finsupp.basisSingleOne (foldedMatrix c) =
      foldedDifferential c := by
  refine Finsupp.basisSingleOne.ext fun x => Finsupp.ext fun y => ?_
  rw [Matrix.toLin_self]
  simp [foldedDifferential_single_apply, foldedMatrix, Finsupp.single_apply]

/-- The rank of the folded matrix is that of the folded differential. -/
theorem rank_foldedMatrix :
    (foldedMatrix c).rank = finrank K (LinearMap.range (foldedDifferential c)) := by
  classical
  rw [Matrix.rank_eq_finrank_range_toLin _ Finsupp.basisSingleOne Finsupp.basisSingleOne,
    toLin_foldedMatrix]

/-- The differential over power series squares to zero when the folded one does. -/
theorem seriesMatrix_mul_self (H : IsGradedBy c M) (hpos : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : ∀ v, foldedDifferential c (foldedDifferential c v) = 0) :
    seriesMatrix c * seriesMatrix c = 0 := by
  classical
  have hD : foldedMatrix c * foldedMatrix c = 0 := by
    apply (Matrix.toLin Finsupp.basisSingleOne Finsupp.basisSingleOne).injective
    rw [Matrix.toLin_mul _ Finsupp.basisSingleOne, toLin_foldedMatrix, map_zero]
    exact LinearMap.ext hsq
  ext1 z x
  have key : ∀ y, seriesMatrix c z y * seriesMatrix c y x =
      PowerSeries.C (foldedMatrix c z y * foldedMatrix c y x) *
        PowerSeries.X ^ ((2 - M x + M z) / 2).toNat := fun y => by
    rw [seriesMatrix_apply H hpos, seriesMatrix_apply H hpos, map_mul]
    by_cases h : foldedMatrix c z y = 0 ∨ foldedMatrix c y x = 0
    · rcases h with h | h <;> simp [h]
    push Not at h
    obtain ⟨n, hn, hn'⟩ := degree_of_foldedMatrix_ne_zero H hpos h.1
    obtain ⟨m, hm, hm'⟩ := degree_of_foldedMatrix_ne_zero H hpos h.2
    rw [mul_mul_mul_comm, ← pow_add]
    congr 2
    omega
  rw [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_congr rfl fun y _ => key y,
    ← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, hD]
  simp

/-- The rank of a square matrix does not change in a larger field. -/
theorem rank_map_field {L : Type*} [Field L] (f : K →+* L) (D : Matrix G G K) :
    (D.map f).rank = D.rank := by
  classical
  obtain ⟨V, U, e, hV, hU, hD⟩ := exists_rank_normal_form D
  have hf := congrArg (Matrix.map · f) hD
  simp only [Matrix.map_mul] at hf
  have hV' : IsUnit (V.map f).det := (isUnit_iff_isUnit_det _).1 (hV.map f.mapMatrix)
  have hU' : IsUnit (U.map f).det := (isUnit_iff_isUnit_det _).1 (hU.map f.mapMatrix)
  rw [← rank_mul_eq_right_of_isUnit_det (V.map f) (D.map f) hV',
    ← rank_mul_eq_left_of_isUnit_det (U.map f) (V.map f * D.map f) hU', hf, ← submatrix_map,
    fromBlocks_map, ← diagonal_one, ← diagonal_zero, diagonal_map f.map_zero, diagonal_map
    f.map_zero, Matrix.map_zero f f.map_zero, Matrix.map_zero f f.map_zero, fromBlocks_diagonal,
    submatrix_diagonal_equiv, rank_diagonal]
  refine ((Fintype.card_fin D.rank).symm.trans (Fintype.card_congr (Equiv.ofBijective
    (fun j : Fin D.rank => ⟨e.symm (Sum.inl j), by simp⟩) ⟨fun i j h => ?_, fun i => ?_⟩))).symm
  · simpa using congrArg Subtype.val h
  · obtain ⟨i, hi⟩ := i
    rcases h : e i with j | j
    · exact ⟨j, Subtype.ext (by simp [← h])⟩
    · simp [h] at hi

/-- **The rank of a graded differential over Laurent series is that of the folded one.** -/
theorem rank_seriesMatrix (H : IsGradedBy c M) (hpos : ∀ x y n, n < 0 → c x y n = 0) :
    ((seriesMatrix c).map (algebraMap K⟦X⟧ K⸨X⸩)).rank =
      finrank K (LinearMap.range (foldedDifferential c)) := by
  classical
  set φ := algebraMap K⟦X⟧ K⸨X⸩
  set u : K⸨X⸩ := φ PowerSeries.X
  have hu : u ≠ 0 := fun h => PowerSeries.X_ne_zero
    (HahnSeries.ofPowerSeries_injective (h.trans (map_zero φ).symm))
  have heq : (seriesMatrix c).map φ = diagonal (fun y => u ^ (M y / 2)) *
      (foldedMatrix c).map (φ.comp PowerSeries.C) *
        diagonal (fun x => u ^ (1 - M x % 2 - M x / 2)) := by
    refine Matrix.ext fun y x => ?_
    rw [mul_diagonal, diagonal_mul, Matrix.map_apply, Matrix.map_apply, seriesMatrix_apply H hpos,
      map_mul, map_pow, RingHom.comp_apply]
    by_cases h : foldedMatrix c y x = 0
    · simp [h]
    obtain ⟨n, hn, hn'⟩ := degree_of_foldedMatrix_ne_zero H hpos h
    rw [← zpow_natCast, mul_comm (φ _), mul_right_comm (u ^ (M y / 2)), ← zpow_add₀ hu]
    exact congrArg (fun m : ℤ => u ^ m * _) (by omega)
  rw [heq, rank_mul_eq_left_of_isUnit_det _ _ (by
      rw [det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.2 fun _ _ => zpow_ne_zero _ hu),
    rank_mul_eq_right_of_isUnit_det _ _ (by
      rw [det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.2 fun _ _ => zpow_ne_zero _ hu),
    rank_map_field, rank_foldedMatrix]

end FloerTheory.InfinityTriangle
