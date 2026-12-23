/-
Coordinates on a half space, extended to the whole space.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Positive times

A map which is smooth where the first coordinate is positive has a smooth extension to the whole
space, which agrees with it where this coordinate is at least one.

## Main definitions

* `FurtherProofs.PropertyP.positiveTime`: a smooth function with positive values which is the
  identity from one on.
* `FurtherProofs.PropertyP.extendTime F`: the extension.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.PropertyP

/-- A smooth function with positive values which is the identity from the time one on. -/
def positiveTime (t : ℝ) : ℝ :=
  t.smoothTransition * t + (1 - t.smoothTransition)

theorem contDiff_positiveTime : ContDiff ℝ ∞ positiveTime :=
  (Real.smoothTransition.contDiff.mul contDiff_id).add
    (contDiff_const.sub Real.smoothTransition.contDiff)

theorem positiveTime_of_one_le {t : ℝ} (ht : 1 ≤ t) : positiveTime t = t := by
  rw [positiveTime, Real.smoothTransition.one_of_one_le ht]
  ring

theorem positiveTime_pos (t : ℝ) : 0 < positiveTime t := by
  have h0 := Real.smoothTransition.nonneg t
  have h1 := Real.smoothTransition.le_one t
  rcases le_or_gt t 0 with ht | ht
  · rw [positiveTime, Real.smoothTransition.zero_of_nonpos ht]
    norm_num
  · rcases h1.lt_or_eq with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h0 ht.le) (sub_pos.2 h)
    · rw [positiveTime, h]
      linarith

variable {M : Type*}

/-- The extension of a map defined where the first coordinate is positive. -/
def extendTime (F : (Fin 4 → ℝ) → M) (p : Fin 4 → ℝ) : M :=
  F (p + Pi.single 0 (positiveTime (p 0) - p 0))

variable {F : (Fin 4 → ℝ) → M} {p : Fin 4 → ℝ}

theorem extendTime_of_one_le (hp : 1 ≤ p 0) : extendTime F p = F p := by
  simp [extendTime, positiveTime_of_one_le hp]

theorem extendTime_eventuallyEq (hp : 1 < p 0) : extendTime F =ᶠ[𝓝 p] F := by
  filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hp] with y hy
  exact extendTime_of_one_le (le_of_lt hy)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M]

theorem contMDiff_extendTime (hF : ContMDiffOn 𝓘(ℝ, Fin 4 → ℝ) I ∞ F {p | 0 < p 0}) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) I ∞ (extendTime F) := by
  refine hF.comp_contMDiff (contDiff_id.add
    ((ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) 0).contDiff.comp
      ((contDiff_positiveTime.comp (contDiff_apply ℝ ℝ 0)).sub
        (contDiff_apply ℝ ℝ 0)))).contMDiff fun p => ?_
  show 0 < p 0 + Pi.single (M := fun _ : Fin 4 => ℝ) 0 (positiveTime (p 0) - p 0) 0
  simpa using positiveTime_pos (p 0)

end FurtherProofs.PropertyP
