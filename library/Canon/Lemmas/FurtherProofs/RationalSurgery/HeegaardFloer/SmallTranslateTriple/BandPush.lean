/-
Pushing a surface along the fibres of disjoint bands.
-/
import Canon.Lemmas.FloerAnalysis.HS.CircleBand
import Canon.Lemmas.HeegaardFloer.Degree

/-!
# Pushes along the fibres of bands

A change of height `t ↦ f (s, t)` of the strip that is periodic in the angle, increasing in the
height and the identity near the edges moves each point of a band along its fibre.  Continued by
the identity it is an orientation preserving diffeomorphism of the surface that keeps every
radius of the bands.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SmallTranslate

open _root_.FloerAnalysis

/-- A real linear map of the plane multiplies signed areas by its determinant. -/
theorem signedArea_map_eq_det (L : ℂ →L[ℝ] ℂ) (u v : ℂ) :
    signedArea (L u) (L v) = L.det * signedArea u v := by
  have hL : ∀ w : ℂ, L w = w.re • L 1 + w.im • L Complex.I := fun w => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [show L.det = signedArea (L 1) (L Complex.I) by
      rw [HeegaardFloer.ModelDisk.clm_det]
      simp [HeegaardFloer.ModelDisk.clmHol, HeegaardFloer.ModelDisk.clmAnti, signedArea,
        Complex.normSq_apply]
      ring, hL u, hL v]
  simp [signedArea]
  ring

end FurtherProofs.RationalSurgery.FloerAnalysis.SmallTranslate

end
