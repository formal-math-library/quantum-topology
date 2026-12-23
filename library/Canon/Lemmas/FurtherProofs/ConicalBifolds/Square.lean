/-
Squares across some of the axes.
-/
import Canon.InstantonFloer.Webs.Cobordism.Conical

/-!
# Squares across axes

The conical charts of a bifold are squares across some axes.  Such a map is quadratic on rays across
these axes, and at the origin its derivative is the projection to the other axes.

## Main definition

* `FurtherProofs.ConicalBifolds.along J`: the projection to the axes which are not in `J`.

## Main results

* `FurtherProofs.ConicalBifolds.square_smul`: squares on rays.
* `FurtherProofs.ConicalBifolds.hasFDerivAt_square`: the derivative at the origin.
-/

open scoped ContDiff Topology
open Filter InstantonWeb

noncomputable section

namespace FurtherProofs.ConicalBifolds

variable {n : ℕ} {J : Finset (Fin n)} {q : Coord n → Coord n}

/-- The projection to the axes which are not in `J`. -/
def along (J : Finset (Fin n)) : Coord n →L[ℝ] Coord n :=
  LinearMap.toContinuousLinearMap
    { toFun := stretch J 0
      map_add' := fun v w => by
        ext k
        by_cases hk : k ∈ J <;> simp [stretch, hk]
      map_smul' := fun r v => by
        ext k
        by_cases hk : k ∈ J <;> simp [stretch, hk] }

theorem along_apply (J : Finset (Fin n)) (v : Coord n) : along J v = stretch J 0 v := rfl

/-- The projection is a projection. -/
theorem along_along (J : Finset (Fin n)) (v : Coord n) : along J (along J v) = along J v := by
  ext k
  by_cases hk : k ∈ J <;> simp [along_apply, stretch, hk]

theorem stretch_eq (J : Finset (Fin n)) (r : ℝ) (v : Coord n) :
    stretch J r v = along J v + r • (v - along J v) := by
  ext k
  by_cases hk : k ∈ J <;> simp [along_apply, stretch, hk]

theorem along_eq_zero_iff {v : Coord n} : along J v = 0 ↔ ∀ k ∉ J, v k = 0 := by
  refine ⟨fun h k hk => ?_, fun h => ?_⟩
  · simpa [along_apply, stretch, hk] using congrArg (fun w : Coord n => w k) h
  · ext k
    by_cases hk : k ∈ J
    · simp [along_apply, stretch, hk]
    · simp [along_apply, stretch, hk, h k hk]

theorem stretch_eq_smul {v : Coord n} (hv : along J v = 0) (r : ℝ) : stretch J r v = r • v := by
  rw [stretch_eq, hv, zero_add, sub_zero]

section Square

variable (hq : IsSquareAcross J q)
include hq

theorem along_square (v : Coord n) : along J (q v) = along J v := hq.1 v

theorem square_zero : q 0 = 0 := by
  have h := hq.2.2.1 0
  rw [← along_apply, map_zero, sub_zero, sub_zero, norm_zero, zero_pow two_ne_zero] at h
  exact norm_eq_zero.1 h

theorem square_smul {v : Coord n} (hv : along J v = 0) {r : ℝ} (hr : 0 ≤ r) :
    q (r • v) = r ^ 2 • q v := by
  rw [← stretch_eq_smul hv, hq.2.1 r hr, stretch_eq_smul ((along_square hq v).trans hv)]

/-- A square across some axes is differentiable at the origin. -/
theorem hasFDerivAt_square : HasFDerivAt q (along J) 0 := by
  have hO : (fun v => q v - along J v) =O[𝓝 0] fun v => ‖v - 0‖ ^ 2 :=
    .of_bound ((1 + ‖along J‖) ^ 2) (.of_forall fun v => by
      rw [along_apply, hq.2.2.1, sub_zero, norm_pow, norm_norm, ← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      rw [← along_apply]
      linarith [(along J).le_opNorm v])
  have h := (hO.hasFDerivAt one_lt_two).add (along J).hasFDerivAt
  rw [zero_add] at h
  exact h.congr_of_eventuallyEq (.of_forall fun v => (sub_add_cancel (q v) _).symm)

/-- A square across some axes is continuous at the origin. -/
theorem tendsto_square : Tendsto q (𝓝 0) (𝓝 0) := by
  have h := (hasFDerivAt_square hq).continuousAt.tendsto
  rwa [square_zero hq] at h

end Square

end FurtherProofs.ConicalBifolds
