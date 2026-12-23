/-
The winding family and the cores: a nice diagram.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandLens
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingFrame

/-!
# The distinguished point of the winding family and the cores

Each translate meets its core twice, so the two bound two lenses in its band, and the wound
longitude meets the meridian once.  Every other region holds the basepoint, as the surface is
connected off the bands, the wound longitude and the meridian.  So the diagram of the winding
family and the cores is nice.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open FurtherProofs.RationalSurgery
open _root_.FloerAnalysis.Isotopy

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  (F : WindingFrame S d)

omit [RiemannSurface S] [Nonempty S] in
/-- The bands of a frame are positive at angle zero. -/
theorem isPositiveAt_band (j : Fin d) : IsPositiveAt (F.band j) 0 := by
  have h := F.band_pos j (0, 0) (by simp)
  have hd := (((F.isBand j).contMDiff (0, 0)).mdifferentiableAt (by simp)).mfderiv
  simp only [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe, range_id,
    fderivWithin_univ, chartAt_self_eq, mfld_simps] at hd
  rw [hd] at h
  exact h

end WindingFrame

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
