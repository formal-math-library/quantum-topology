/-
The model surface with the half-twisted band of a crossing: the sets.
-/
import Canon.Lemmas.Knot.CrossingBand.Position

/-!
# The model surface with the half-twisted band of a crossing: the sets

Let the surface `F` with boundary link `L` be in smoothing position, and let `K` be the link `L`
with the standard smoothing in the standard ball replaced by the crossing `σ`.  The surface with
the band, `F ∪ crossingBand σ ∩ Skein.standardBall`, is the band in the open cube of half-side
`3`, and is `F` outside the closed cube of half-side `2`; the link `K` is the edge of the band in
the open cube and is `L` outside the closed cube.

## Main statements

* `Knot.IsSmoothingPosition.union_crossingBand_inter_cube`,
  `Knot.IsSmoothingPosition.union_crossingBand_inter_compl`: the surface with the band, in the
  open cube and outside the closed cube.
* `Knot.IsCrossingOf.carrier_inter_cube`, `Knot.IsCrossingOf.carrier_inter_compl`: the link with
  the crossing, in the open cube and outside the closed cube.
-/

open scoped Manifold
open Set

namespace Knot

variable {n : ℕ} {σ : ℝ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {i j : Fin (n + 2)}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)} {k : Fin (n + 1)} {a₁ a₂ c : ℝ}

/-- The open cube of half-side `3` lies in the standard ball. -/
theorem openCube_subset_standardBall :
    {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| < 3} ⊆ Skein.standardBall :=
  fun _ hp k => (hp k).le

/-- The open cube of half-side `3` is an open set. -/
theorem isOpen_openCube : IsOpen {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| < 3} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const

/-- The complement of the closed cube of half-side `2` is an open set. -/
theorem isOpen_compl_closedCube : IsOpen ({p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| ≤ 2}ᶜ) := by
  rw [isOpen_compl_iff]
  simp only [ofPred_forall]
  exact isClosed_iInter fun k => isClosed_le (by fun_prop) continuous_const

/-- A point is in the open cube of half-side `3` or outside the closed cube of half-side `2`. -/
theorem mem_openCube_of_notMem_compl {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∉ ({p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| ≤ 2}ᶜ)) :
    p ∈ {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| < 3} :=
  fun k => lt_of_le_of_lt (not_not.1 hp k) (by norm_num)

/-- In the open cube of half-side `3` the surface with the band is the band. -/
theorem IsSmoothingPosition.union_crossingBand_inter_cube (hpos : IsSmoothingPosition L F i j) :
    (F ∪ crossingBand σ ∩ Skein.standardBall) ∩ {p | ∀ k, |p k| < 3} =
      crossingBand σ ∩ {p | ∀ k, |p k| < 3} := by
  ext p
  constructor
  · rintro ⟨hp | hp, hW⟩
    · have h : p ∈ cornerRegion ∩ Skein.standardBall := by
        rw [← hpos.surface]
        exact ⟨hp, openCube_subset_standardBall hW⟩
      exact ⟨cornerRegion_subset_crossingBand σ h.1, hW⟩
    · exact ⟨hp.1, hW⟩
  · rintro ⟨hp, hW⟩
    exact ⟨Or.inr ⟨hp, openCube_subset_standardBall hW⟩, hW⟩

/-- Outside the closed cube of half-side `2` the surface with the band is the surface. -/
theorem IsSmoothingPosition.union_crossingBand_inter_compl (hpos : IsSmoothingPosition L F i j) :
    (F ∪ crossingBand σ ∩ Skein.standardBall) ∩ {p | ∀ k, |p k| ≤ 2}ᶜ =
      F ∩ {p | ∀ k, |p k| ≤ 2}ᶜ := by
  ext p
  constructor
  · rintro ⟨hp | hp, hV⟩
    · exact ⟨hp, hV⟩
    · refine ⟨?_, hV⟩
      by_contra hpF
      have hpc : p ∉ cornerRegion := fun h => hpF
        (hpos.surface.symm.subset ⟨h, hp.2⟩).1
      obtain ⟨h0, h1, h2⟩ := crossingBand_diff_cornerRegion_subset σ ⟨hp.1, hpc⟩
      refine hV fun k => ?_
      fin_cases k
      · exact (h0.trans (by norm_num)).le
      · exact (h1.trans (by norm_num)).le
      · exact h2.trans (by norm_num)
  · rintro ⟨hp, hV⟩
    exact ⟨Or.inl hp, hV⟩

/-- In the open cube of half-side `3` the link with the crossing is the edge of the band. -/
theorem IsCrossingOf.carrier_inter_cube (hK : IsCrossingOf σ L K k a₁ a₂ c) :
    K.carrier ∩ {p | ∀ k, |p k| < 3} = crossingEdge σ ∩ {p | ∀ k, |p k| < 3} := by
  ext p
  constructor
  · rintro ⟨hp, hW⟩
    exact ⟨(hK.inter.subset ⟨hp, openCube_subset_standardBall hW⟩).1, hW⟩
  · rintro ⟨hp, hW⟩
    exact ⟨(hK.inter.symm.subset ⟨hp, openCube_subset_standardBall hW⟩).1, hW⟩

/-- The third coordinate of a point of the edge of the band is at most `1` in absolute value. -/
theorem abs_two_le_one_of_mem_crossingEdge (hσ : σ = 1 ∨ σ = -1)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ crossingEdge σ) : |p 2| ≤ 1 := by
  have key : ∀ x : ℝ, |σ * Skein.hill x| ≤ 1 := by
    intro x
    have h0 := Skein.hill_nonneg x
    have h1 := Skein.hill_le_one x
    rcases hσ with rfl | rfl
    · rw [one_mul, abs_of_nonneg h0]
      exact h1
    · rw [neg_one_mul, abs_neg, abs_of_nonneg h0]
      exact h1
  rcases hp with ⟨-, h⟩ | ⟨-, h⟩
  · rw [h]
    exact key _
  · rw [h, abs_neg]
    exact key _

/-- Outside the closed cube of half-side `2` the link with the crossing is the old link. -/
theorem IsCrossingOf.carrier_inter_compl (hσ : σ = 1 ∨ σ = -1)
    (hpos : IsSmoothingPosition L F i j) (hK : IsCrossingOf σ L K k a₁ a₂ c) :
    K.carrier ∩ {p | ∀ k, |p k| ≤ 2}ᶜ = L.carrier ∩ {p | ∀ k, |p k| ≤ 2}ᶜ := by
  -- a point with small third coordinate outside the cube has a large first or second coordinate
  have hbig : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ ({p | ∀ k, |p k| ≤ 2}ᶜ : Set _) →
      |p 2| ≤ 1 → 2 ≤ |p 0| ∨ 2 ≤ |p 1| := by
    intro p hV h2
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    refine hV fun k => ?_
    fin_cases k
    · exact hcon.1.le
    · exact hcon.2.le
    · exact h2.trans (by norm_num)
  ext p
  constructor
  · rintro ⟨hp, hV⟩
    refine ⟨?_, hV⟩
    by_cases hB : p ∈ Skein.standardBall
    · have he : p ∈ crossingEdge σ := (hK.inter.subset ⟨hp, hB⟩).1
      have hs : p ∈ smoothingArcs :=
        (mem_crossingEdge_iff_mem_smoothingArcs hσ
          (hbig p hV (abs_two_le_one_of_mem_crossingEdge hσ he))).1 he
      exact (hpos.carrier.symm.subset ⟨hs, hB⟩).1
    · exact (hK.sdiff.subset ⟨hp, hB⟩).1
  · rintro ⟨hp, hV⟩
    refine ⟨?_, hV⟩
    by_cases hB : p ∈ Skein.standardBall
    · have hs : p ∈ smoothingArcs := (hpos.carrier.subset ⟨hp, hB⟩).1
      have h2 : |p 2| ≤ 1 := by
        rw [hs.1, abs_zero]
        exact zero_le_one
      have he : p ∈ crossingEdge σ :=
        (mem_crossingEdge_iff_mem_smoothingArcs hσ (hbig p hV h2)).2 hs
      exact (hK.inter.symm.subset ⟨he, hB⟩).1
    · exact (hK.sdiff.symm.subset ⟨hp, hB⟩).1

end Knot
