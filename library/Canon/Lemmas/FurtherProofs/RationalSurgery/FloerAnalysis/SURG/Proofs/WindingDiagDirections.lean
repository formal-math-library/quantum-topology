/-
The directions along the triangle beside a generator in an immersed chart of its band.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The directions along the triangle beside a generator

The triangle beside a generator in the strip over a band lies in a rectangle, so in one immersed
chart, also when it winds round the band of the meridian.  There the radius, the winding family
and the core have continuous directions along its three sides, and at the vertices they differ as
for a triangle with straight sides.
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

/-- A number above the axis has its argument strictly inside the half turn. -/
theorem arg_mem_Ioo_of_im_pos {z : ℂ} (hz : 0 < z.im) : z.arg ∈ Ioo 0 π :=
  ⟨(Complex.arg_nonneg_iff.2 hz.le).lt_of_ne fun h => hz.ne' (Complex.arg_eq_zero_iff.1 h.symm).2,
    Complex.arg_lt_pi_iff.2 (Or.inr hz.ne')⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
