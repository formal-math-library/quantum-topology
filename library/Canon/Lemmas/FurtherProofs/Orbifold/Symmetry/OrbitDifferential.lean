/-
The differential of the orbits of generators and their degrees.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Differential
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitDegrees

/-!
# Trajectories between orbits and degrees

Trajectories of index one join generators of different degrees modulo two.  So do those between the
orbits of a group of automorphisms.

## Main results

* `FurtherProofs.Orbifold.FloerSlice.Symmetry.degree_of_differential_ne_zero`: the differential
  has **degree one**.
* `FurtherProofs.Orbifold.FloerSlice.Symmetry.differential_eq_zero`: slices of degree zero have no
  differential.
-/

noncomputable section

namespace FurtherProofs.Orbifold.FloerSlice.Symmetry

variable {N : FloerSlice} (S : N.Symmetry)

/-- **The differential has degree one.** -/
theorem degree_of_differential_ne_zero {s t : S.Orbit} (h : S.differential s t ≠ 0) :
    S.degree t = S.degree s + 1 := by
  obtain ⟨y, hy, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [← (Finset.mem_filter.1 hy).2, S.degree_orbit, N.degree_of_differential_ne_zero h]
  rfl

/-- There are no trajectories if all degrees are zero. -/
theorem differential_eq_zero (h : S.degree = 0) : S.differential = 0 := by
  ext s t
  by_contra h1
  have h2 := S.degree_of_differential_ne_zero h1
  rw [h] at h2
  exact zero_ne_one (h2.trans (zero_add 1))

end FurtherProofs.Orbifold.FloerSlice.Symmetry
