/-
The associator of configuration space integrals.
-/
import Canon.Lemmas.Jacobi.Strands.Collision.Limits
import Canon.Lemmas.Jacobi.Strands.GroupLike

/-!
# The associator

Three lines stand on the first axis, the outer ones at `0` and `1`.  The associator is the
holonomy of the middle one moving from `1` down to `0`; it is the limit of the segments that stay
inside.  Deleting a line gives one, exchanging the outer lines gives the inverse, and there are no
terms of odd degree.

## Main definitions

* `Jacobi.Strands.axisFeet`: feet on the first axis.
* `Jacobi.Strands.associatorSeries`: the associator.

## Main results

* `Jacobi.Strands.termTendsto_associatorSeries`
* `Jacobi.Strands.cable_associatorSeries_delete`
* `Jacobi.Strands.associatorSeries_mul_cable_swap`
* `Jacobi.Strands.component_associatorSeries_of_odd`

This file contains lemmas and auxiliary definitions only.
-/

open Filter Real
open scoped Topology

noncomputable section

namespace Jacobi.Strands

variable {n n' : ℕ}

/-- The feet on the first axis. -/
def axisFeet (x : Fin n → ℝ) : Feet n := fun i => ![x i, 0]

/-- **The associator**: three lines, the middle one moves from the last to the first. -/
def associatorSeries :
    GradedCompletion (TangleSpace.degreePart ℝ (fun _ : Fin 3 => SiteKind.interval)) :=
  segment (axisFeet ![0, 1, 1]) (axisFeet ![0, 0, 1])

/-- **The associator is the limit of the segments inside.** -/
theorem termTendsto_associatorSeries {ι : Type*} {l : Filter ι} {α β : ι → ℝ}
    (hα : Tendsto α l (𝓝 1)) (hβ : Tendsto β l (𝓝 0)) (h : ∀ᶠ c in l, β c < α c) :
    TermTendsto (fun c => segment (axisFeet ![0, α c, 1]) (axisFeet ![0, β c, 1])) l
      associatorSeries := by
  refine TermTendsto.congr' (termTendsto_holonomy_ends (axisFeet ![0, 1, 1])
    (axisFeet ![0, 0, 1] - axisFeet ![0, 1, 1]) (A := fun c => 1 - α c) (B := fun c => 1 - β c)
    (a := 0) (b := 1) (by simpa using hα.const_sub 1) (by simpa using hβ.const_sub 1)) ?_
  filter_upwards [h] with c hc
  rw [← segment_part _ _ (by linarith : (1 : ℝ) - α c < 1 - β c)]
  congr 1 <;> funext i j <;> fin_cases i <;> fin_cases j <;> simp [axisFeet]

/-- The group-like associator. -/
theorem associatorSeries_mem_groupLikeSeries :
    associatorSeries ∈ groupLikeSeries ℝ (Fin 3) :=
  holonomy_mem_groupLikeSeries _ _ zero_le_one

/-- The associator has no terms of odd degree. -/
theorem component_associatorSeries_of_odd {d : ℕ} (hd : Odd d) :
    GradedCompletion.component _ d associatorSeries = 0 := by
  rw [associatorSeries, segment, component_holonomy]
  exact holonomyTerm_eq_zero_of_odd (fun i => by fin_cases i <;> simp [axisFeet])
    (fun i => by fin_cases i <;> simp [axisFeet]) hd 0 1

/-- **Deleting a line gives one.** -/
theorem cable_associatorSeries_delete (i : Fin 3) :
    cable (fun a => some (i.succAbove a)) associatorSeries = 1 := by
  rw [associatorSeries, cable_segment]
  have key : ∀ {P Q : Feet 2} {μ : ℝ} {w : Fin 2 → ℝ},
      (∀ a j, P a j = μ * Q a j + w j) → segment P Q = 1 := fun {P Q μ w} h => by
    have e := segment_mul_symm P Q
    rwa [segment_eq_one_of_radial h, mul_one] at e
  fin_cases i
  · refine key (μ := 0) (w := ![1, 0]) fun a j => ?_
    fin_cases a <;> fin_cases j <;> simp [axisFeet]
  · refine key (μ := 1) (w := 0) fun a j => ?_
    fin_cases a <;> fin_cases j <;> simp [axisFeet]
  · refine segment_eq_one_of_radial (μ := 0) (w := 0) fun a j => ?_
    fin_cases a <;> fin_cases j <;> simp [axisFeet, Fin.succAbove]

/-- **Exchanging the outer lines gives the inverse.** -/
theorem cable_swap_associatorSeries :
    cable (fun a => some (Equiv.swap (0 : Fin 3) 2 a)) associatorSeries =
      segment (axisFeet ![0, 0, 1]) (axisFeet ![0, 1, 1]) := by
  rw [associatorSeries, cable_segment, ← segment_rotate π]
  refine (segment_congr_move one_pos ![1, 0] ![1, 0] ?_ ?_).symm <;>
    intro a j <;> fin_cases a <;> fin_cases j <;>
    simp [axisFeet, planeMap, Equiv.swap_apply_def]

/-- **Skew symmetry.** -/
theorem associatorSeries_mul_cable_swap :
    associatorSeries * cable (fun a => some (Equiv.swap (0 : Fin 3) 2 a)) associatorSeries = 1 ∧
      cable (fun a => some (Equiv.swap (0 : Fin 3) 2 a)) associatorSeries * associatorSeries =
        1 := by
  rw [cable_swap_associatorSeries]
  exact ⟨segment_mul_symm _ _, segment_mul_symm _ _⟩

end Jacobi.Strands

end
