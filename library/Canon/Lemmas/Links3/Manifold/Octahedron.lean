import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The surface of an octahedron is a topological sphere

The surface `|x₀| + |x₁| + |x₂| = 1` of the regular octahedron is the image of the round unit sphere
under a homeomorphism of `ℝ³` onto itself.
-/

open Set

namespace Published3

/-- A homeomorphism of `ℝ³` carries the round unit sphere onto the surface of an octahedron. -/
theorem exists_homeomorph_image_sphere_eq_octahedron :
    ∃ φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      φ '' Metric.sphere 0 1 = {x | |x 0| + |x 1| + |x 2| = 1} := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => |x 0| + |x 1| + |x 2|
  have hg : Continuous g := by fun_prop
  have hadd : ∀ x y, g (x + y) ≤ g x + g y := fun x y => by
    have h0 := abs_add_le (x 0) (y 0)
    have h1 := abs_add_le (x 1) (y 1)
    have h2 := abs_add_le (x 2) (y 2)
    simp only [g, PiLp.add_apply]
    linarith
  have hsmul : ∀ (c : ℝ) x, 0 ≤ c → g (c • x) = c * g x := fun c x hc => by
    simp only [g, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    ring
  let s : Set (EuclideanSpace ℝ (Fin 3)) := {x | g x ≤ 1}
  have hconv : Convex ℝ s := fun x hx y hy a b ha hb hab => by
    have hx' : g x ≤ 1 := hx
    have hy' : g y ≤ 1 := hy
    change g (a • x + b • y) ≤ 1
    calc g (a • x + b • y) ≤ a * g x + b * g y := by
          rw [← hsmul a x ha, ← hsmul b y hb]; exact hadd _ _
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by rw [mul_one, mul_one, hab]
  have hint : {x | g x < 1} ⊆ interior s :=
    interior_maximal (fun x (hx : g x < 1) => show g x ≤ 1 from hx.le)
      (isOpen_lt hg continuous_const)
  have hbdd : Bornology.IsBounded s := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨1, fun x hx => ?_⟩
    have hx' : |x 0| + |x 1| + |x 2| ≤ 1 := hx
    have hsq : |x 0| ^ 2 + |x 1| ^ 2 + |x 2| ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2),
        mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
        mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2)),
        mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2))]
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_three]
    exact hsq
  obtain ⟨h, -, -, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv
    ⟨0, hint (by simp [g])⟩ hbdd
  refine ⟨h.symm, ?_⟩
  rw [← hf, ← image_comp, h.symm_comp_self, image_id]
  refine Subset.antisymm (frontier_le_subset_eq hg continuous_const) fun x hx => ?_
  have hx' : g x = 1 := hx
  refine ⟨subset_closure hx'.le, fun hxi => ?_⟩
  have htend : Filter.Tendsto (fun t : ℝ => t • x) (nhdsWithin 1 (Ioi 1)) (nhds x) := by
    have : Continuous fun t : ℝ => t • x := by fun_prop
    exact (this.tendsto' 1 x (one_smul ℝ x)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht1⟩ := ((htend.eventually (mem_interior_iff_mem_nhds.1 hxi)).and
    self_mem_nhdsWithin).exists
  have ht' : g (t • x) ≤ 1 := ht
  rw [hsmul t x (zero_le_one.trans (le_of_lt ht1)), hx', mul_one] at ht'
  exact absurd ht1 (not_lt.2 ht')

end Published3
