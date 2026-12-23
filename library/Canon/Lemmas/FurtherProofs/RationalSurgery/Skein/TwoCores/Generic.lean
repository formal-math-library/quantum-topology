/-
General position with respect to the parallel circles of a tube.
-/
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# General position with respect to parallel circles

The circles parallel to the core of a tube `π : ℝ³ → M` are the level sets of the normal
coordinates `Skein.tubeNormal π`, which take values in the plane.  A smooth curve of `M` meets
only a one-dimensional family of them, so arbitrarily small normal coordinates `w` exist whose
circle misses countably many given curves.  For two tubes, the pairs `(w₁, w₂)` such that at one
time `u` a surface `(u, s) ↦ g (u, s)` meets the first circle and a surface `(u, s') ↦ g' (u, s')`
meets the second form the image of a three-dimensional set in a four-dimensional space; so there
are arbitrarily small pairs for which this happens at no time.

Both are instances of the fact that a countable union of images of open sets of a vector space
under continuously differentiable maps into a space of larger dimension has dense complement.

## Main results

* `Skein.dense_compl_iUnion_image_of_contDiffOn`: the dimension count.
-/

open Set Function Metric
open scoped ContDiff Topology

namespace FurtherProofs.RationalSurgery.Skein

/-- A countable union of images of open subsets of a finite-dimensional space under continuously
differentiable maps into a space of larger dimension has dense complement. -/
theorem dense_compl_iUnion_image_of_contDiffOn {P F : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {ι : Type*} [Countable ι] {f : ι → P → F} {D : ι → Set P}
    (hD : ∀ k, IsOpen (D k)) (hf : ∀ k, ContDiffOn ℝ 1 (f k) (D k))
    (hdim : Module.finrank ℝ P < Module.finrank ℝ F) : Dense (⋃ k, f k '' D k)ᶜ := by
  refine dense_compl_of_dimH_lt_finrank ?_
  rw [dimH_iUnion]
  refine lt_of_le_of_lt (b := ((Module.finrank ℝ P : ℕ) : ENNReal)) (iSup_le fun k => ?_)
    (by exact_mod_cast hdim)
  refine (dimH_image_le_of_locally_lipschitzOn fun q hq => ?_).trans ?_
  · have hat : ContDiffAt ℝ 1 (f k) q := (hf k q hq).contDiffAt ((hD k).mem_nhds hq)
    obtain ⟨C, t, ht, hlip⟩ := hat.exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hlip⟩
  · calc dimH (D k) ≤ dimH (univ : Set P) := dimH_mono (subset_univ _)
      _ = Module.finrank ℝ P := Real.dimH_univ_eq_finrank _

end FurtherProofs.RationalSurgery.Skein
