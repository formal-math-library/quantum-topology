import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Monotone.Union

/-!
# Uniqueness of tubes

Let `T` and `T'` be two tubular neighbourhoods of a link `L` in a Hausdorff 3-manifold `M`. There is
a homeomorphism of `M` that fixes `L` pointwise and carries the solid tori, the boundary tori and
the exterior of `T` onto those of `T'`
(`FurtherProofs.DInvariant.Knot.Tube.exists_homeomorph_image_eq`). In particular the exterior of a
link does not depend on the tube, up to homeomorphism
(`FurtherProofs.DInvariant.Knot.Tube.nonempty_homeomorph_exterior`).

The homeomorphism is a composition of three radial homeomorphisms.  Near the core the disc
coordinate of `T`, read in the coordinates of `T'`, is a smooth map `ψ` whose derivative across
the core is injective; by a first order estimate its norm increases strictly along the rays of
the discs of `T'`, so that a small solid torus of `T` is star-shaped in each disc of `T'` and a
radial homeomorphism in the coordinates of `T'` carries it onto a round solid torus of `T'`.  Two
further radial homeomorphisms, in the coordinates of `T` and of `T'`, adjust the radii.
-/

open scoped ContDiff Topology

open Set Metric

namespace FurtherProofs.DInvariant.Knot.Tube

/-! ### Estimates in the plane -/

/-! ### The comparison profile -/

/-! ### Pushing fibrewise maps of the plane along a tube -/

/-! ### Radial maps of the plane with a prescribed norm -/

/-! ### Shrinking a tube -/

/-! ### The disc coordinate of a tube -/

/-! ### The transition between two tubes of a link -/

/-! ### Comparing two tubes of a link -/

/-- Every real number differs by an integer multiple of `2π` from a point of `[0, 2π]`. -/
theorem exists_mem_Icc_add_int_mul (t : ℝ) :
    ∃ t₀ ∈ Icc (0 : ℝ) (2 * Real.pi), ∃ k : ℤ, t = t₀ + k * (2 * Real.pi) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi), ⟨?_, ?_⟩, ⌊t / (2 * Real.pi)⌋, by ring⟩
  · have h1 := Int.floor_le (t / (2 * Real.pi))
    rw [le_div_iff₀ hpi] at h1
    linarith
  · have h1 := Int.lt_floor_add_one (t / (2 * Real.pi))
    rw [div_lt_iff₀ hpi] at h1
    linarith

end FurtherProofs.DInvariant.Knot.Tube
