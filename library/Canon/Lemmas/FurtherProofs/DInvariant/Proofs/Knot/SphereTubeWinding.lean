import Canon.Lemmas.Knot.SphereTubeMap
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FundamentalGroup.GreatCircleLoops

/-!
# Loops around the great circle of the 3-sphere

The complement of the great circle `x 2 = x 3 = 0` of the 3-sphere has infinite cyclic fundamental
group; the isomorphism `FurtherProofs.DInvariant.Sphere3.groupEquivOfEq` sends a loop to the
number of times its last two coordinates wind around the origin. This file evaluates it on the loops
that run on the `k` times twisted tube `Knot.SphereTube.tubeMap k` of the great circle: the parallel
winds `k` times and the meridian once. The loops are taken in the complement of any set that is
equal to the great circle, and are given by their points only.

## Main results

* `FurtherProofs.DInvariant.Knot.SphereTube.range_greatCircle`: the image of the knot
  `Knot.SphereTube.greatCircle` is the great circle. -/

open Metric unitInterval

namespace FurtherProofs.DInvariant.Knot.SphereTube

open _root_.Knot.SphereTube

/-- The image of the knot `Knot.SphereTube.greatCircle` is the great circle `x 2 = x 3 = 0`. -/
theorem range_greatCircle (i : Fin 1) :
    Set.range (greatCircle i) = Sphere3.greatCircle := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    have h := coe_greatCircle i t
    constructor
    · show (greatCircle i t).1 2 = 0
      rw [h]
      simp
    · show (greatCircle i t).1 3 = 0
      rw [h]
      simp
  · intro hx
    have h2 : x.1 2 = 0 := hx.1
    have h3 : x.1 3 = 0 := hx.2
    have hn : ‖(x.1 : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.1 x.2, one_pow]
    rw [Sphere3.norm_sq_eq, h2, h3] at hn
    have hn' : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := by linarith
    obtain ⟨t, ht0, ht1⟩ : ∃ t : ℝ, Real.cos t = x.1 0 ∧ Real.sin t = x.1 1 := by
      have hz : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ = 1 := by
        rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
          Complex.normSq_mk]
        linarith
      refine ⟨Complex.arg ⟨x.1 0, x.1 1⟩, ?_, ?_⟩
      · have := Complex.cos_arg (x := ⟨x.1 0, x.1 1⟩) (by
          intro h0
          rw [h0, norm_zero] at hz
          exact zero_ne_one hz)
        rw [this, hz, div_one]
      · have := Complex.sin_arg (⟨x.1 0, x.1 1⟩ : ℂ)
        rw [this, hz, div_one]
    refine ⟨t, ?_⟩
    apply Subtype.ext
    rw [coe_greatCircle]
    ext j
    fin_cases j
    · simpa using ht0
    · simpa using ht1
    · simpa using h2.symm
    · simpa using h3.symm

end FurtherProofs.DInvariant.Knot.SphereTube
