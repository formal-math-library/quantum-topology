/-
Three parallel tori in the thickened torus, taken together.
-/
import Canon.Lemmas.Manifold3.BoundaryParallel
import Canon.Lemmas.Manifold3.ParallelLevels
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.TopManifold.Boundary

/-!
# Three parallel tori in the thickened torus

## Main results

* `Manifold3.ParallelLevels.isPi1Injective`: the levels are injective on fundamental groups.
* `Manifold3.ParallelLevels.not_isBoundaryParallel`: taken together, the levels are not parallel to
  the boundary, although each of them is.
-/

open Set
open scoped unitInterval

namespace Manifold3.ParallelLevels

/-- The three levels are injective on fundamental groups: the boundary circle of a singular disc
lies on one level, onto which the thickened torus retracts. -/
theorem isPi1Injective : IsPi1Injective levels := by
  refine isPi1Injective_of_forall_exists_extension fun d hd hmem => ?_
  have hone : ‖(((⟨1, by simp⟩ : Metric.closedBall (0 : ℂ) 1)) : ℂ)‖ = 1 := by simp
  refine ⟨fun z => ((d z).1, (d ⟨1, by simp⟩).2), by fun_prop, ?_, fun z hz => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact hmem _ hone
  · exact Prod.ext rfl (height_eq_of_isPreconnected isPreconnected_unitCircle_closedBall
      hd.continuousOn hmem hone hz)

/-- The three levels, taken together, are not parallel to the boundary: a product region from the
middle level to the boundary would cross one of the others. -/
theorem not_isBoundaryParallel : ¬ IsBoundaryParallel levels := by
  intro hpar
  rw [isBoundaryParallel_iff_of_boundary_eq TopManifold.boundary_torus_prod_unitInterval] at hpar
  obtain ⟨h, hemb, h0, h1, -⟩ := hpar
  let s : levels := ⟨((1, 1), ⟨1 / 2, by norm_num, by norm_num⟩), Or.inr (Or.inl rfl)⟩
  have hc : Continuous fun t : unitInterval => ((h (s, t)).2 : ℝ) := by
    have := hemb.continuous
    fun_prop
  have hstart : ((h (s, 0)).2 : ℝ) = 1 / 2 := by rw [h0]
  obtain ⟨t, ht⟩ : ∃ t : unitInterval,
      ((h (s, t)).2 : ℝ) = 1 / 4 ∨ ((h (s, t)).2 : ℝ) = 3 / 4 := by
    rcases h1 s with h2 | h2
    · have hend : ((h (s, 1)).2 : ℝ) = 0 := by rw [h2]; rfl
      obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 hc
        (show (1 / 4 : ℝ) ∈ Icc _ _ by rw [hstart, hend]; constructor <;> norm_num)
      exact ⟨t, Or.inl ht⟩
    · have hend : ((h (s, 1)).2 : ℝ) = 1 := by rw [h2]; rfl
      obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hc
        (show (3 / 4 : ℝ) ∈ Icc _ _ by rw [hstart, hend]; constructor <;> norm_num)
      exact ⟨t, Or.inr ht⟩
  have hmem : h (s, t) ∈ levels := by
    rcases ht with ht | ht
    · exact Or.inl ht
    · exact Or.inr (Or.inr ht)
  have heq : (⟨h (s, t), hmem⟩ : levels) = s :=
    congrArg Prod.fst (hemb.injective (h0 ⟨h (s, t), hmem⟩))
  have h3 : ((h (s, t)).2 : ℝ) = 1 / 2 :=
    congrArg (fun q : levels => ((q.1.2 : unitInterval) : ℝ)) heq
  rcases ht with ht | ht <;> rw [h3] at ht <;> norm_num at ht

end Manifold3.ParallelLevels
