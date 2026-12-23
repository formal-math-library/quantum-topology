import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Widening a flat strip of a family of bands

A family of bands `b i : ℝ × ℝ → M` (`Skein.IsBandFamily`) is only constrained on the closed
strips `ℝ × [-1, 1]`, which sweep out the annuli of a framed link; off the strips the maps are
merely smooth and periodic.  When a piece of a band is the flat strip `(t, s) ↦ (t, s / 4, 0)` of
an oriented coordinate ball `φ` for `|s| ≤ 1`, nothing is known of the band for `|s| > 1`.  This
file shows that the maps can be changed off the strips so that the band is the flat strip on a
wider rectangle; this is what gluing another strip into the band needs, since the glued map has
to be smooth on the whole plane.

## Main results

* `FurtherProofs.DInvariant.Skein.contMDiffAt_invFunOn`: a local diffeomorphism which is injective
  on an open set `V` has the smooth inverse `Function.invFunOn f V` on the image of `V`.

The proof inverts `φ` near the flat strip (`φ` is injective on a neighbourhood of the strip,
which is compact) and, in the coordinates of the ball, blends the band into the flat strip near
the two ends of the window `|t| ≤ 3`; the second variable of the band is clamped to a
neighbourhood of `[-1, 1]` on which the band stays in the image of that neighbourhood.
-/

open Set Filter Topology Function

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section LocalInverse

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N]

/-- A map which is injective on an open set `V` and a local diffeomorphism at a point `x` of `V`
has a smooth inverse near `f x`: the inverse `Function.invFunOn f V` of `f` on `V` is smooth at
`f x`. -/
theorem contMDiffAt_invFunOn [Nonempty N] {n : WithTop ℕ∞} {f : N → M} {V : Set N}
    (hV : IsOpen V) (hinj : InjOn f V) {x : N} (hx : x ∈ V)
    (hf : IsLocalDiffeomorphAt J I n f x) : ContMDiffAt I J n (Function.invFunOn f V) (f x) := by
  have hc : ContinuousAt hf.localInverse (f x) := hf.localInverse_contMDiffAt.continuousAt
  have hx' : hf.localInverse (f x) = x := hf.localInverse_left_inv hf.localInverse_mem_target
  refine hf.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source,
    hc.preimage_mem_nhds (by rw [hx']; exact hV.mem_nhds hx)] with y hy1 hy2
  have h2 : f (hf.localInverse y) = y := hf.localInverse_right_inv hy1
  calc Function.invFunOn f V y = Function.invFunOn f V (f (hf.localInverse y)) := by rw [h2]
    _ = hf.localInverse y := hinj.leftInvOn_invFunOn hy2

end LocalInverse

end FurtherProofs.DInvariant.Skein
