/-
The first coefficient of the kernel on a spectral curve on the sphere.
-/
import Canon.Lemmas.FurtherTheory.ArctanCurve.Path
import Canon.Lemmas.FurtherTheory.FinitePart.GenusZero
import Canon.Lemmas.FurtherTheory.FinitePart.Series
import Canon.Lemmas.FurtherNotions.ArctanSegment

/-!
# The kernel of the curve `u = i arctan s²`, `v = -2i arctan s` for two real numbers

## Main results

* `FurtherNotions.ArctanSegment.coeff_one_chainSeries_eq`: the first coefficient of the series.
-/

noncomputable section

open Set TopologicalRecursion
open scoped Manifold OnePoint Real

namespace FurtherNotions.ArctanSegment

open Canon.Models.RiemannSphereOnePoint FurtherTheory

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The branch of `v` along the path. -/
theorem isLogBranch_segment (a b : ℝ) : IsLogBranch ArctanCurve.ℓ (segment a b) (branch a b) := by
  refine ⟨Continuous.continuousOn (by unfold branch; fun_prop), fun t _ => ?_⟩
  have h := (ArctanCurve.isLogBranch_path (a + t * (b - a))).2 1 ⟨zero_le_one, le_rfl⟩
  rwa [ArctanCurve.branch, ArctanCurve.path, mul_one] at h

/-- The first coefficient of the series of the path. -/
theorem coeff_one_chainSeries_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    PowerSeries.coeff 1 (chainSeries ArctanCurve.curve (fun _ : Fin 1 => 1) ![segment a b]) =
      (((a⁻¹ - b⁻¹) ^ 3 - (b - a) ^ 3) / 24 +
        (a⁻¹ ^ 3 - b⁻¹ ^ 3 + (a⁻¹ - b⁻¹) - (b ^ 3 - a ^ 3) - (b - a)) / 96 : ℝ) := by
  have hI : IsIterated (iteratedIntegral (X := OnePoint ℂ)) := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  have h0 : ∀ e : Fin 3 → Fin 1, ![segment a b] ∘ e = fun _ => segment a b := fun e =>
    funext fun i => congrArg ![segment a b] (Subsingleton.elim (e i) 0)
  rw [coeff_one_chainSeries, ← comp_cons_elim0]
  simp only [h0, integral_form_zero_three hI ha hb, Fintype.sum_unique, Finset.prod_const_one,
    one_mul]
  refine (congrArg (_ + ·) (integral_form_one_one hI ha hb)).trans ?_
  push_cast
  ring

end FurtherNotions.ArctanSegment

end
