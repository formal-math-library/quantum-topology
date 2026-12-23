import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.CoreRegion
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Stage

/-!
# The coordinates near the double locus over three close points

## Main results

* `SeidelSmith.contDiff_coreProjection`: the projections depend holomorphically on the point.
* `SeidelSmith.isCoreChart_coreChart`: the chart gives coordinates near the double locus.
-/

open Function FurtherProofs.SeidelSmith SymplecticKhovanov
open scoped ContDiff Matrix.Norms.Frobenius

namespace SeidelSmith

variable {n : ℕ} (i : Fin n)

/-- The projections depend holomorphically on the point. -/
theorem contDiff_coreProjection : ContDiff ℂ ω (coreProjection i) :=
  contDiff_iff_contDiffAt.2 fun _ => contDiffAt_matrix fun a b =>
    (contDiff_kernelProjection contDiff_const contDiff_const
      (isSmoothFamily_shifted contDiff_const contDiff_id) a b).contDiffAt

/-- The chart is holomorphic. -/
theorem contDiff_coreChart : ContDiff ℂ ω (coreChart i) :=
  contDiff_cubicChart_apply _ _ _

variable {i}

/-- **Coordinates near the double locus** over three close points. -/
theorem isCoreChart_coreChart (hi : Injective (withPoint i 0)) :
    IsCoreChart (fun _ => withPoint i 0)
      fun x : ℝ × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) => coreChart i x.2 where
  contDiff := ((contDiff_coreChart i).of_le le_top).restrict_scalars ℝ |>.comp contDiff_snd
  differentiable _ := (contDiff_coreChart i).differentiable (by simp)
  apply_zero s Q := by
    rw [coreChart, cubicChart_zero (t := 0), linearChart, linearChart, linearModel_zero,
      linearModel_zero]
  bijective s _ Q hQ := by
    have h := bijective_fderiv_cubicChart (k₀ := ⟨i.val, by omega⟩) (by have := i.2; omega) hi hQ
      fun k hk h => hk (hi (h.trans (withPoint_self i 0).symm))
    rwa [withPoint_self] at h

end SeidelSmith
