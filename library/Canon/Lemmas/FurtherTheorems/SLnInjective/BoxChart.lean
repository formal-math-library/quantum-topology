/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionDefs
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# The boxes over the faces of an ideal triangulation

Over every face the part of the thickened surface above the bottom is a box for tangles: it has
coordinates defined on the whole space, in which the bottom is the plane `x₀ = 0`.

## Main definitions

* `FurtherTheorems.SLnInjective.boxDistance`: the distance from the edges at a height in the box.
* `FurtherTheorems.SLnInjective.boxChart`: the coordinates of the box over a face.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- There is a smooth increasing positive function which is `t + 1/8` for `t ≥ 0`. -/
theorem exists_boxDistance : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ t, 0 < deriv ρ t) ∧ (∀ t, 0 < ρ t) ∧
    ∀ t, 0 ≤ t → ρ t = t + 1 / 8 := by
  obtain ⟨ρ, hρ, hρ', hl, hr⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (f := fun t => Real.exp t / 16) (g := fun t => t + 1 / 8) (a := -1) (b := 0)
    (Real.contDiff_exp.div_const _) (contDiff_id.add contDiff_const)
    (fun t => by simp [Real.exp_pos]) (fun t => by simp) (by norm_num)
    (by
      have := Real.exp_le_one_iff.2 (show (-1 : ℝ) ≤ 0 by norm_num)
      norm_num
      linarith)
  refine ⟨ρ, hρ, hρ', fun t => ?_, hr⟩
  rcases le_total t (-1) with h | h
  · rw [hl t h]
    positivity
  · refine lt_of_lt_of_le ?_ ((strictMono_of_deriv_pos hρ').monotone h)
    rw [hl (-1) le_rfl]
    positivity

/-- The distance from the edges at a height in the box over a face: a smooth increasing positive
function which is `t + 1/8` for `t ≥ 0`. -/
def boxDistance : ℝ → ℝ :=
  exists_boxDistance.choose

/-- The distance is a smooth function of the height in the box. -/
theorem contDiff_boxDistance : ContDiff ℝ ∞ boxDistance :=
  exists_boxDistance.choose_spec.1

/-- The distance increases with the height in the box. -/
theorem deriv_boxDistance_pos (t : ℝ) : 0 < deriv boxDistance t :=
  exists_boxDistance.choose_spec.2.1 t

/-- The box is over the open face. -/
theorem boxDistance_pos (t : ℝ) : 0 < boxDistance t :=
  exists_boxDistance.choose_spec.2.2.1 t

/-- The distance above the bottom. -/
theorem boxDistance_of_nonneg {t : ℝ} (ht : 0 ≤ t) : boxDistance t = t + 1 / 8 :=
  exists_boxDistance.choose_spec.2.2.2 t ht

/-- The coordinates of the box over a face, from the coordinates `κ` of the face: the plane
`x₀ = 0` is at the distance `1/8` from the edges. -/
def boxChart {S : Type*} (κ : EuclideanSpace ℝ (Fin 2) → S) (ε : Fin 3 → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : S × ℝ :=
  thickChart κ ε !₂[boxDistance (q 0), q 1 + 3, q 2]

/-- The coordinates above the bottom. -/
theorem boxChart_of_nonneg {S : Type*} (κ : EuclideanSpace ℝ (Fin 2) → S) (ε : Fin 3 → ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : 0 ≤ q 0) :
    boxChart κ ε q = thickChart κ ε !₂[q 0 + 1 / 8, q 1 + 3, q 2] := by
  rw [boxChart, boxDistance_of_nonneg hq]

/-- The box over a face is the part above the bottom. -/
theorem image_boxChart {S : Type*} (κ : EuclideanSpace ℝ (Fin 2) → S) (ε : Fin 3 → ℝ) :
    boxChart κ ε '' {q | 0 ≤ q 0} = thickChart κ ε '' {p | 1 / 8 ≤ p 0} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    rw [boxChart_of_nonneg κ ε hq]
    exact ⟨_, by simpa using hq, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hp' : 0 ≤ p 0 - 1 / 8 := sub_nonneg.2 hp
    refine ⟨!₂[p 0 - 1 / 8, p 1 - 3, p 2], by simpa using hp', ?_⟩
    rw [boxChart_of_nonneg κ ε (by simpa using hp')]
    congr 1
    ext i
    fin_cases i <;> simp

end FurtherTheorems.SLnInjective
