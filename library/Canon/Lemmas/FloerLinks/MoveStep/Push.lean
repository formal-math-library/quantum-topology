/-
Pushes of a normed space along one direction.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Pushes along a direction

A push moves each point `x` by `ζ x` times a fixed vector `n`, with `ζ` smooth, bounded and so
slowly varying in that direction that `1 + dζ(n)` stays positive; in the other directions `ζ` may
be as steep as wanted.  It is a diffeomorphism, and so is each of its multiples `t • ζ` for `t` in
`[0, 1]`.

## Main definitions

* `FloerLinks.MoveStep.PushData`: the data of a push.
* `FloerLinks.MoveStep.PushData.homeo`: the push at a time.

## Main results

* `FloerLinks.MoveStep.PushData.contDiff_homeo_symm`: its inverse is smooth.
-/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace FloerLinks.MoveStep

/-- The data of a push: how far, and in which direction. -/
structure PushData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The distance. -/
  dist : E → ℝ
  /-- The direction. -/
  dir : E
  /-- The bound on the distance. -/
  bound : ℝ
  contDiff_dist : ContDiff ℝ ∞ dist
  abs_dist_le : ∀ x, |dist x| ≤ bound
  slope : ∀ x, -1 < fderiv ℝ dist x dir

namespace PushData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : PushData E)

/-- The time cut down to the unit interval. -/
def time (t : ℝ) : ℝ := max 0 (min 1 t)

/-- The cut time lies in the unit interval. -/
theorem time_mem (t : ℝ) : time t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The point pushed during the time `t`. -/
def map (t : ℝ) (x : E) : E := x + (time t * P.dist x) • P.dir

/-- The pushes are smooth in the point. -/
theorem contDiff_map (t : ℝ) : ContDiff ℝ ∞ (P.map t) :=
  contDiff_id.add ((contDiff_const.mul P.contDiff_dist).smul contDiff_const)

/-- The pushes are continuous in the time and the point. -/
theorem continuous_map : Continuous fun q : ℝ × E => P.map q.1 q.2 :=
  continuous_snd.add ((((continuous_const.max (continuous_const.min continuous_id)).comp
    continuous_fst).mul (P.contDiff_dist.continuous.comp continuous_snd)).smul continuous_const)

/-- Nothing moves at the start. -/
@[simp]
theorem map_zero (x : E) : P.map 0 x = x := by simp [map, time]

/-- The full push. -/
@[simp]
theorem map_one (x : E) : P.map 1 x = x + P.dist x • P.dir := by simp [map, time]

/-- The factor by which a push stretches the lines in its direction. -/
theorem stretch_pos (t : ℝ) (x : E) : 0 < 1 + time t * fderiv ℝ P.dist x P.dir := by
  obtain ⟨h0, h1⟩ := time_mem t
  have h := P.slope x
  rcases eq_or_lt_of_le h0 with h0 | h0
  · simp [← h0]
  · nlinarith [mul_lt_mul_of_pos_left h h0]

/-- Along a line in its direction a push is increasing. -/
theorem strictMono_line (t : ℝ) (x : E) :
    StrictMono fun s : ℝ => s + time t * P.dist (x + s • P.dir) := by
  refine strictMono_of_hasDerivAt_pos (f' := fun s : ℝ =>
    1 + time t * fderiv ℝ P.dist (x + s • P.dir) P.dir) (fun s => ?_)
    fun s => P.stretch_pos t _
  have hl : HasDerivAt (fun s : ℝ => x + s • P.dir) P.dir s := by
    simpa using ((hasDerivAt_id s).smul_const P.dir).const_add x
  exact (hasDerivAt_id s).add
    ((((P.contDiff_dist.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hl)).const_mul _)

/-- Pushes are bijective. -/
theorem bijective_map (t : ℝ) : Function.Bijective (P.map t) := by
  constructor
  · intro x y h
    simp only [map] at h
    set a := time t * P.dist x
    set b := time t * P.dist y
    have hy : y = x + (a - b) • P.dir := by
      rw [sub_smul, add_sub, h]
      abel
    have h0 : (fun s : ℝ => s + time t * P.dist (x + s • P.dir)) 0 =
        (fun s : ℝ => s + time t * P.dist (x + s • P.dir)) (a - b) := by
      simp [← hy, a, b]
    have := (P.strictMono_line t x).injective h0
    rw [← this] at hy
    simpa using hy.symm
  · intro z
    have hc : Continuous fun s : ℝ => s + time t * P.dist (z + s • P.dir) :=
      continuous_id.add (continuous_const.mul (P.contDiff_dist.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))))
    have hb : ∀ s : ℝ, |time t * P.dist (z + s • P.dir)| ≤ P.bound := fun s => by
      rw [abs_mul, abs_of_nonneg (time_mem t).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (time_mem t).2).trans (P.abs_dist_le _)
    obtain ⟨s, hs⟩ := hc.surjective
      (tendsto_atTop_mono (f := fun s => s + -P.bound)
        (fun s => add_le_add le_rfl (abs_le.1 (hb s)).1)
        (tendsto_atTop_add_const_right _ _ tendsto_id))
      (tendsto_atBot_mono
        (fun s => add_le_add le_rfl (abs_le.1 (hb s)).2)
        (tendsto_atBot_add_const_right _ _ tendsto_id)) 0
    refine ⟨z + s • P.dir, ?_⟩
    show z + s • P.dir + _ • P.dir = z
    rw [add_assoc, ← add_smul]
    simp only at hs
    rw [hs, zero_smul, add_zero]

/-- The derivative of a push, with its inverse. -/
def mapDeriv (t : ℝ) (x : E) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.id ℝ E + (time t • fderiv ℝ P.dist x).smulRight P.dir)
    (ContinuousLinearMap.id ℝ E -
      ((1 + time t * fderiv ℝ P.dist x P.dir)⁻¹ • time t • fderiv ℝ P.dist x).smulRight P.dir)
    (fun v => by
      have h := (P.stretch_pos t x).ne'
      set L := fderiv ℝ P.dist x
      simp only [add_apply, sub_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        smul_apply, map_add, map_smul, smul_eq_mul]
      match_scalars
      · simp
      · field_simp
        ring)
    (fun v => by
      have h := (P.stretch_pos t x).ne'
      set L := fderiv ℝ P.dist x
      simp only [add_apply, sub_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        smul_apply, map_sub, map_smul, smul_eq_mul]
      match_scalars
      · simp
      · field_simp
        ring)

/-- It is the derivative. -/
theorem hasFDerivAt_map (t : ℝ) (x : E) :
    HasFDerivAt (P.map t) (P.mapDeriv t x : E →L[ℝ] E) x :=
  (hasFDerivAt_id x).add
    (((P.contDiff_dist.differentiable (by simp) x).hasFDerivAt.const_mul (time t)).smul_const P.dir)

variable [CompleteSpace E]

/-- Pushes are open maps. -/
theorem isOpenMap_map (t : ℝ) : IsOpenMap (P.map t) :=
  isOpenMap_iff_nhds_le.2 fun x =>
    (((P.contDiff_map t).contDiffAt.hasStrictFDerivAt' (P.hasFDerivAt_map t x)
      (by simp)).map_nhds_eq_of_equiv).ge

/-- The push at the time `t`. -/
def homeo (t : ℝ) : E ≃ₜ E :=
  Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective _ (P.bijective_map t))
    (P.contDiff_map t).continuous (P.isOpenMap_map t)

@[simp]
theorem homeo_apply (t : ℝ) (x : E) : P.homeo t x = P.map t x := rfl

/-- The inverse of a push is smooth. -/
theorem contDiff_homeo_symm (t : ℝ) : ContDiff ℝ ∞ (P.homeo t).symm :=
  (P.homeo t).contDiff_symm (f₀' := P.mapDeriv t) (P.hasFDerivAt_map t) (P.contDiff_map t)

/-- A point that is not moved is not moved back either. -/
theorem homeo_symm_apply_of_dist_eq_zero {t : ℝ} {x : E} (h : P.dist x = 0) :
    (P.homeo t).symm x = x :=
  (P.homeo t).symm_apply_eq.2 (by simp [map, h])

/-- A point goes back against the direction, by the distance of the point it comes from. -/
theorem homeo_symm_eq_sub (y : E) :
    (P.homeo 1).symm y = y - P.dist ((P.homeo 1).symm y) • P.dir := by
  have h := (P.homeo 1).apply_symm_apply y
  rw [homeo_apply, map_one] at h
  exact eq_sub_of_add_eq h

end PushData

end FloerLinks.MoveStep
