import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnds
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip

/-!
# The strip coordinates of the disc

## Main results

* `Published2.Links.HolomorphicTriangle.contDiffOn_stripInv`: the strip coordinates are smooth on
  the closed disc without `±i`.
-/

open scoped ContDiff Real
open HeegaardFloer FloerAnalysis

namespace Published2.Links.HolomorphicTriangle

/-- The coordinates of the strip are smooth functions on the closed disc without `±i`. -/
theorem contDiffOn_stripInv :
    ContDiffOn ℝ ∞ (fun z : ℂ => ((stripInv z).re, (stripInv z).im))
      {z : ℂ | ‖z‖ ≤ 1 ∧ z ≠ -Complex.I ∧ z ≠ Complex.I} := by
  refine (contDiffOn_stripCoordinate.congr fun z _ => re_stripInv z).prodMk fun z hz => ?_
  have hd : ContDiffAt ℝ ∞ halfPlanePoint z :=
    ((contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))).div
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))
      (one_sub_I_mul_ne_zero hz.2.1) : ContDiffAt ℂ ∞ halfPlanePoint z).restrict_scalars ℝ
  have h0 := (halfPlanePoint_mem hz.1 hz.2.1 hz.2.2).2
  refine ContDiffAt.contDiffWithinAt ?_
  rw [show (fun z => (stripInv z).im) = fun z => -(Real.log ‖halfPlanePoint z‖) / π from
    funext im_stripInv]
  exact ((hd.norm ℝ h0).log (norm_ne_zero_iff.2 h0)).neg.div_const π

end Published2.Links.HolomorphicTriangle
