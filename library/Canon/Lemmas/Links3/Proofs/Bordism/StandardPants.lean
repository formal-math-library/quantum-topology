import Canon.GoldmanTuraev.PlanarSurface
import Canon.Lemmas.Bordism.SlabChartPieces
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The standard pair of pants

The classification of surface bordisms uses a standard pair of pants `BordismB.pantsDomain` in the
complex plane.  It is the official planar surface `GoldmanTuraev.PlanarSurface` with two holes,
whose outer circle is the unit circle and whose holes have the radius `1 / 12` and the centres
`-1 / 4` and `1 / 4`, the complex plane being identified with the Euclidean plane by real and
imaginary part.
-/

noncomputable section

open Metric Set

namespace Published3.Links.StandardPants

/-- The unit disc with two holes of radius `1 / 12` about `-1 / 4` and `1 / 4`, with the base point
of angle `θ`. -/
def surface (θ : ℝ) : GoldmanTuraev.PlanarSurface 2 where
  centre := 0
  radius := 1
  holeCentre i := Complex.orthonormalBasisOneI.repr (![-(1 / 4), 1 / 4] i)
  holeRadius _ := 1 / 12
  baseAngle := θ
  radius_pos := one_pos
  holeRadius_pos _ := by norm_num
  subset_ball i := by
    refine closedBall_subset_ball' ?_
    rw [dist_zero_right, LinearIsometryEquiv.norm_map]
    fin_cases i <;> norm_num
  disjoint i j hij := by
    refine closedBall_disjoint_closedBall ?_
    rw [LinearIsometryEquiv.dist_map, Complex.dist_eq]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num

/-- **The standard pair of pants** of the complex plane is this planar surface. -/
theorem image_pantsDomain (θ : ℝ) :
    Complex.orthonormalBasisOneI.repr '' BordismB.pantsDomain = (surface θ).carrier := by
  ext y
  obtain ⟨z, rfl⟩ := Complex.orthonormalBasisOneI.repr.surjective y
  rw [Complex.orthonormalBasisOneI.repr.injective.mem_set_image]
  simp [BordismB.pantsDomain, GoldmanTuraev.PlanarSurface.carrier, surface, Complex.dist_eq]

end Published3.Links.StandardPants
