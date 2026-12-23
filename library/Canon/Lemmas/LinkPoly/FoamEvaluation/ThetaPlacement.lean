import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Three discs along a circle in space

The triangle with corners `(0, 0, 0)`, `(3, 0, 0)`, `(0, 3, 0)`, the cones over its boundary from
`(1, 1, h)` and `(1, 1, -h)` for `h = 1` or `h = -1`, and that from `(1, 1, 0)`: nine triangles,
two of which meet only in what their common corners span.

* `GlFoam.theta_hull_inter`: the nine triangles form an embedded triangulation.
* `GlFoam.theta_affineIndependent`: none of them is degenerate.
-/

namespace GlFoam

/-- A point of the hull of three points has weights. -/
theorem exists_weights_of_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Fin 3 → E}
    {x : E} (hx : x ∈ convexHull ℝ (Set.range p)) :
    ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • p i = x := by
  refine convexHull_min (t := {y | ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    ∑ i, w i • p i = y}) ?_ ?_ hx
  · rintro _ ⟨j, rfl⟩
    exact ⟨Pi.single j 1, fun i => by rw [Pi.single_apply]; split_ifs <;> norm_num,
      by simp, by simp [Pi.single_apply]⟩
  · rintro _ ⟨u, hu, hu1, rfl⟩ _ ⟨w, hw, hw1, rfl⟩ a b ha hb hab
    refine ⟨a • u + b • w, fun i => ?_, ?_, ?_⟩
    · have := hu i
      have := hw i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hu1, hw1, hab]
    · simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

set_option maxHeartbeats 4000000 in
/-- The nine triangles of three discs along a circle meet only in their common corners' spans. -/
theorem theta_hull_inter (h : ℝ) (hh : h = 1 ∨ h = -1) (t t' : Fin 9) :
    let v : Fin 9 → Fin 3 → Fin 6 := ![![0, 1, 3], ![1, 2, 3], ![2, 0, 3], ![0, 1, 4], ![1, 2, 4],
      ![2, 0, 4], ![1, 0, 5], ![2, 1, 5], ![0, 2, 5]]
    let place : Fin 6 → (ℝ × ℝ) × ℝ :=
      ![((0, 0), 0), ((3, 0), 0), ((0, 3), 0), ((1, 1), h), ((1, 1), -h), ((1, 1), 0)]
    convexHull ℝ (Set.range (place ∘ v t)) ∩ convexHull ℝ (Set.range (place ∘ v t')) ⊆
      convexHull ℝ (place '' (Set.range (v t) ∩ Set.range (v t'))) := by
  intro v place x ⟨hx, hx'⟩
  obtain ⟨a, ha, ha1, rfl⟩ := exists_weights_of_mem_convexHull hx
  obtain ⟨b, hb, hb1, e⟩ := exists_weights_of_mem_convexHull hx'
  have key : ∀ i, (∀ j, v t' j ≠ v t i) → a i = 0 := by
    have h0 := ha 0
    have h1 := ha 1
    have h2 := ha 2
    have k0 := hb 0
    have k1 := hb 1
    have k2 := hb 2
    simp only [Fin.sum_univ_three] at ha1 hb1 e
    intro i hi
    rcases hh with rfl | rfl <;> fin_cases t <;> fin_cases t' <;> fin_cases i <;>
      first
        | exact absurd (by decide) (hi 0)
        | exact absurd (by decide) (hi 1)
        | exact absurd (by decide) (hi 2)
        | (simp [v, place, Prod.ext_iff] at e ⊢
           linarith)
  classical
  rw [← Finset.sum_filter_of_ne (p := fun i => ∃ j, v t' j = v t i)]
  · refine (convex_convexHull ℝ _).sum_mem (fun i _ => ha i) ?_ fun i hi => ?_
    · rw [← ha1]
      exact Finset.sum_filter_of_ne fun i _ hi => by_contra fun hn => hi (key i (not_exists.1 hn))
    · exact subset_convexHull ℝ _ ⟨v t i, ⟨⟨i, rfl⟩, (Finset.mem_filter.1 hi).2⟩, rfl⟩
  · intro i _ hi
    by_contra hn
    exact hi (by simp [key i (not_exists.1 hn)])

set_option maxHeartbeats 1000000 in
/-- None of the nine triangles is degenerate. -/
theorem theta_affineIndependent (h : ℝ) (hh : h = 1 ∨ h = -1) (t : Fin 9) :
    let v : Fin 9 → Fin 3 → Fin 6 := ![![0, 1, 3], ![1, 2, 3], ![2, 0, 3], ![0, 1, 4], ![1, 2, 4],
      ![2, 0, 4], ![1, 0, 5], ![2, 1, 5], ![0, 2, 5]]
    let place : Fin 6 → (ℝ × ℝ) × ℝ :=
      ![((0, 0), 0), ((3, 0), 0), ((0, 3), 0), ((1, 1), h), ((1, 1), -h), ((1, 1), 0)]
    AffineIndependent ℝ (place ∘ v t) := by
  intro v place
  rw [affineIndependent_iff_of_fintype]
  intro w hw hs i
  rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_three] at hs
  rw [Fin.sum_univ_three] at hw
  rcases hh with rfl | rfl <;> fin_cases t <;> fin_cases i <;>
    (simp [v, place, Prod.ext_iff] at hs ⊢
     linarith)

end GlFoam
