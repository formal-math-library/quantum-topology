/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.PeripheralHomology

/-!
# The preferred longitude of a knot in the 3-sphere

The curves on the boundary of a tube that run once along the knot are the parallels of the
parametrisations of the tube.  Their classes in the knot group are the products of one of them with
the powers of the meridian, and exactly one of these is homologically trivial: the longitude.

## Main results

* `Knot.IsTube.eq_longitude_iff`
-/

open Metric

namespace Knot.IsTube

variable {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **The longitude of a knot in the 3-sphere** is the only curve on the boundary of the tube that
runs once along the knot and is homologically trivial in the complement. -/
theorem eq_longitude_iff (h : IsTube K ν) (p : Circle × Circle)
    (g : FundamentalGroup ↥Kᶜ (h.boundaryTorus p)) :
    g = h.longitude p ↔
      (∃ n : ℤ, g = h.parallel p * h.meridian p ^ n) ∧ Abelianization.of g = 1 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hu : ∃! n : ℤ, Abelianization.of (h.parallel p * h.meridian p ^ n) = 1 :=
    existsUnique_of_exists_of_unique (h.exists_abelianization_parallel_mul_meridian_zpow p)
      fun m n hm hn => h.zpow_abelianization_meridian_injective p <| by
        simpa only [map_mul, map_zpow, mul_right_inj] using hm.trans hn.symm
  have hs := Classical.choose_spec hu.exists
  rw [longitude, dif_pos hu]
  refine ⟨fun e => ⟨⟨_, e⟩, e ▸ hs⟩, ?_⟩
  rintro ⟨⟨n, rfl⟩, hn⟩
  rw [hu.unique hn hs]

end Knot.IsTube
