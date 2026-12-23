/-
A structure lifted from the cotangent bundle of the sphere joined to the standard one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Lifted.Round
import Canon.Lemmas.FurtherProofs.KnotContact.Lifted.Structure

/-!
# Lifted structures joined to the standard one

A structure `J` that is lifted from the cotangent bundle of the sphere, and is the round one there
at long covectors, is joined to the standard structure far away in `ℝ³`: over a large ball it is
changed to the lift of the round structure at high levels, and outside the ball this is joined to
the standard structure.

## Main definitions

* `KnotContact.joinedStructure Z J`: the structure, at the scale `Z`.
* `KnotContact.levelStructure J τ`: the lifted structure it is at the level `τ Z` over the ball.

## Main results

* `KnotContact.isCylindrical_joinedStructure`, `KnotContact.IsLineStructure.levelStructure`.
* `KnotContact.joinedStructure_eq_self`, `KnotContact.joinedStructure_eq_levelStructure`,
  `KnotContact.joinedStructure_eq_flowStructure`, `KnotContact.joinedStructure_eq_outerStructure`,
  `KnotContact.joinedStructure_eq_standard`.
-/

open Set Filter Topology HolomorphicCurve
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

open StructureModels (standard standard_apply)

/-- A smooth function that is one on `[-1, 1]` and zero outside `[-2, 2]`. -/
def plateau (τ : ℝ) : ℝ :=
  Real.smoothTransition ((4 - τ ^ 2) / 3)

theorem contDiff_plateau : ContDiff ℝ ∞ plateau :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem plateau_nonneg (τ : ℝ) : 0 ≤ plateau τ :=
  Real.smoothTransition.nonneg _

theorem plateau_eq_one {τ : ℝ} (h : |τ| ≤ 1) : plateau τ = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith [(sq_le_one_iff_abs_le_one τ).2 h])

theorem plateau_eq_zero {τ : ℝ} (h : 4 ≤ τ ^ 2) : plateau τ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The cut-off at the distance `√r Z`: it is one up to `√(r - 1) Z`. -/
def ballCutoff (r Z : ℝ) (s : ℝ) : ℝ :=
  Real.smoothTransition (r - s / Z ^ 2)

variable {J : Phase → Phase →L[ℝ] Phase} {Z R r s : ℝ} {x : Phase}

theorem contDiff_ballCutoff : ContDiff ℝ ∞ (ballCutoff r Z) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem ballCutoff_eq_one (hZ : 0 < Z) (h : s ≤ (r - 1) * Z ^ 2) : ballCutoff r Z s = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have := (div_le_iff₀ (pow_pos hZ 2)).2 h
    linarith)

theorem ballCutoff_eq_zero (hZ : 0 < Z) (h : r * Z ^ 2 ≤ s) : ballCutoff r Z s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have := (le_div_iff₀ (pow_pos hZ 2)).2 h
    linarith)

/-- The structure of the round sphere up to the distance `√10 Z`, and the standard one from `√11 Z`
on. -/
def outerStructure (Z : ℝ) : Phase → Phase →L[ℝ] Phase :=
  roundStructure fun q => ballCutoff 11 Z (‖q‖ ^ 2)

/-- The weight of `J`: it is one at levels up to `Z` over the ball of radius `3 Z`. -/
def innerWeight (Z : ℝ) (x : Phase) : ℝ :=
  plateau (level x / Z) * ballCutoff 10 Z (‖x.1‖ ^ 2)

/-- **The lifted structure joined to the standard one** at the scale `Z`. -/
def joinedStructure (Z : ℝ) (J : Phase → Phase →L[ℝ] Phase) (x : Phase) : Phase →L[ℝ] Phase :=
  between (innerWeight Z x) 1 (J x) (outerStructure Z x)

theorem innerWeight_nonneg (Z : ℝ) (x : Phase) : 0 ≤ innerWeight Z x :=
  mul_nonneg (plateau_nonneg _) (Real.smoothTransition.nonneg _)

theorem isCylindrical_outerStructure (Z : ℝ) : IsCylindrical (outerStructure Z) :=
  isCylindrical_roundStructure (contDiff_ballCutoff.comp (contDiff_norm_sq ℝ)) fun _ =>
    Real.smoothTransition.le_one _

theorem isCylindrical_joinedStructure (hJ : IsCylindrical J) (Z : ℝ) :
    IsCylindrical (joinedStructure Z J) := by
  refine isCylindrical_between hJ (isCylindrical_outerStructure Z) ?_ contDiffOn_const
    (fun x => ⟨innerWeight_nonneg Z x, zero_le_one, by linarith [innerWeight_nonneg Z x]⟩)
      fun x c hc => ⟨?_, rfl⟩
  · exact (contDiff_plateau.comp_contDiffOn (contDiffOn_level.div_const Z)).mul
      (contDiff_ballCutoff.comp_contDiffOn (contDiff_fst.norm_sq ℝ).contDiffOn)
  · rw [innerWeight, innerWeight, level_scale x hc]

theorem isInvertible_between (hJ : IsCylindrical J) {J' : Phase → Phase →L[ℝ] Phase}
    (hJ' : IsCylindrical J') (hx : x.2 ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (t • J x + (1 : ℝ) • J' x).IsInvertible :=
  ((hJ.isCompatible hx).conjugate (hJ'.isCompatible hx) ht zero_le_one (by linarith)).1

/-- Far away the structure is the standard one. -/
theorem joinedStructure_eq_standard (hJ : IsCylindrical J) (hZ : 0 < Z) (hx : x.2 ≠ 0)
    (h : 11 * Z ^ 2 ≤ ‖x.1‖ ^ 2) : joinedStructure Z J x = standard x := by
  have h1 := isInvertible_between hJ (isCylindrical_outerStructure Z) hx (innerWeight_nonneg Z x)
  have h2 : innerWeight Z x = 0 := by
    rw [innerWeight, ballCutoff_eq_zero hZ (by nlinarith [pow_pos hZ 2]), mul_zero]
  rw [h2] at h1
  rw [joinedStructure, h2, between_zero h1, outerStructure,
    roundStructure_eq_standard hx (ballCutoff_eq_zero hZ h)]

/-- At levels up to `Z` over the ball nothing changes. -/
theorem joinedStructure_eq_self (hJ : IsCylindrical J) (hZ : 0 < Z) (hx : x.2 ≠ 0)
    (h : ‖x.1‖ ≤ 3 * Z) (hl : |level x| ≤ Z) : joinedStructure Z J x = J x := by
  have h1 := isInvertible_between hJ (isCylindrical_outerStructure Z) hx (innerWeight_nonneg Z x)
  have h2 : innerWeight Z x = 1 := by
    rw [innerWeight, plateau_eq_one, ballCutoff_eq_one hZ, mul_one]
    · nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
    · rwa [abs_div, abs_of_pos hZ, div_le_one hZ]
  rw [h2] at h1
  rw [joinedStructure, h2, between_self h1 (hJ.apply_apply x hx)
    ((isCylindrical_outerStructure Z).apply_apply x hx)]

/-- Up to the distance `√10 Z` the outer structure is the lift of the round one. -/
theorem outerStructure_eq_flowStructure (hZ : 0 < Z) (hx : x.2 ≠ 0) (h : ‖x.1‖ ^ 2 ≤ 10 * Z ^ 2) :
    outerStructure Z x = flowStructure x :=
  roundStructure_eq_flowStructure hx (ballCutoff_eq_one hZ (by linarith))

/-- The structure at the level `τ Z` over the ball of radius `3 Z`. -/
def levelStructure (J : Phase → Phase →L[ℝ] Phase) (τ : ℝ) (x : Phase) : Phase →L[ℝ] Phase :=
  between (plateau τ) 1 (J x) (flowStructure x)

theorem contDiffOn_levelStructure (hJ : IsCylindrical J) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Phase => levelStructure J q.1 q.2) (univ ×ˢ {x | x.2 ≠ 0}) :=
  contDiffOn_between (contDiff_plateau.comp contDiff_fst).contDiffOn contDiffOn_const
    (hJ.contDiffOn.comp contDiffOn_snd fun _ h => h.2)
    (isCylindrical_flowStructure.contDiffOn.comp contDiffOn_snd fun _ h => h.2)
    fun q h => isInvertible_between hJ isCylindrical_flowStructure h.2 (plateau_nonneg q.1)

/-- At every level it is lifted from the cotangent bundle of the sphere. -/
theorem IsLineStructure.levelStructure (hJ : IsLineStructure J) (τ : ℝ) :
    IsLineStructure (levelStructure J τ) := by
  have h0 := plateau_nonneg τ
  have h1 := isCylindrical_flowStructure
  refine ⟨isCylindrical_between hJ.cylindrical h1 contDiffOn_const contDiffOn_const
    (fun _ => ⟨h0, zero_le_one, by linarith⟩) fun _ _ _ => ⟨rfl, rfl⟩, fun x hx => ?_⟩
  exact map_between (isInvertible_between hJ.cylindrical h1 (x := lowest x) hx h0)
    (isInvertible_between hJ.cylindrical h1 hx h0) (hJ.apply_flowMap x hx)
    (isLineStructure_flowStructure.apply_flowMap x hx)

/-- Over the ball of radius `3 Z` the structure is lifted from the sphere at every level. -/
theorem joinedStructure_eq_levelStructure (hZ : 0 < Z) (hx : x.2 ≠ 0) (h : ‖foot x‖ ≤ Z)
    (hl : |level x| ≤ 3 * Z) : joinedStructure Z J x = levelStructure J (level x / Z) x := by
  have h1 := norm_sq_foot_add hx
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have h3 := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at h3
  have h4 : innerWeight Z x = plateau (level x / Z) := by
    by_cases h5 : ‖x.1‖ ^ 2 ≤ 9 * Z ^ 2
    · rw [innerWeight, ballCutoff_eq_one hZ (by linarith), mul_one]
    · rw [innerWeight, plateau_eq_zero, zero_mul]
      rw [div_pow, le_div_iff₀ (pow_pos hZ 2)]
      nlinarith
  rw [joinedStructure, outerStructure_eq_flowStructure hZ hx (by linarith), h4, levelStructure]

/-- Up to the distance `√10 Z` the structure is the lift of the round one where `J` is. -/
theorem joinedStructure_eq_flowStructure (hJ : IsCylindrical J) (hZ : 0 < Z) (hx : x.2 ≠ 0)
    (h : ‖x.1‖ ^ 2 ≤ 10 * Z ^ 2) (hJx : J x = flowStructure x) :
    joinedStructure Z J x = flowStructure x := by
  have h1 := isInvertible_between hJ (isCylindrical_outerStructure Z) hx (innerWeight_nonneg Z x)
  have h2 := outerStructure_eq_flowStructure hZ hx h
  refine ContinuousLinearMap.ext fun v => ?_
  rw [joinedStructure, between_apply_of_eq h1 (by linarith [innerWeight_nonneg Z x])
    (hJ.apply_apply x hx) ((isCylindrical_outerStructure Z).apply_apply x hx)
    (by rw [hJx, h2]), h2]

/-- Outside the ball of radius `3 Z` the structure is the outer one. -/
theorem joinedStructure_eq_outerStructure (hJ : IsCylindrical J) (hZ : 0 < Z)
    (hR : R ^ 2 ≤ 5 * Z ^ 2) (hJR : ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖foot x‖ → J x = flowStructure x)
    (hx : x.2 ≠ 0) (h : 3 * Z ≤ ‖x.1‖) : joinedStructure Z J x = outerStructure Z x := by
  have h0 := pow_le_pow_left₀ (by positivity) h 2
  by_cases h1 : ‖x.1‖ ^ 2 ≤ 10 * Z ^ 2 ∧ R ≤ ‖foot x‖
  · rw [joinedStructure_eq_flowStructure hJ hZ hx h1.1 (hJR x hx h1.2),
      outerStructure_eq_flowStructure hZ hx h1.1]
  have h2 : innerWeight Z x = 0 := by
    rw [innerWeight]
    rw [not_and_or, not_le, not_le] at h1
    rcases h1 with h1 | h1
    · rw [ballCutoff_eq_zero hZ h1.le, mul_zero]
    · have h3 := pow_le_pow_left₀ (norm_nonneg _) h1.le 2
      rw [plateau_eq_zero, zero_mul]
      rw [div_pow, le_div_iff₀ (pow_pos hZ 2)]
      nlinarith [norm_sq_foot_add hx]
  have h3 := isInvertible_between hJ (isCylindrical_outerStructure Z) hx (innerWeight_nonneg Z x)
  rw [h2] at h3
  rw [joinedStructure, h2, between_zero h3]

end KnotContact

end
