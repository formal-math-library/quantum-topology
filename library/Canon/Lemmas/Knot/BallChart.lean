/-
Charts that carry the closed unit ball onto a half-space.
-/
import Canon.Lemmas.Knot.FlatDisc

/-!
# Charts that carry the closed unit ball onto a half-space

## Main results

* `Knot.chart_apply_zero_neg_of_not_mem_closedBall`
* `Knot.chart_apply_zero_eq_zero_of_mem_sphere`
-/

open scoped Manifold ContDiff Topology

/-! ### One-sided conditions and the derivative -/

namespace Knot

/-! ### The unit sphere goes to the boundary hyperplane -/

/-- A chart of `ℝ⁴` that carries the closed unit ball onto a half-space `y₀ ≥ 0` sends the points
outside the ball to the open half-space `y₀ < 0`. -/
theorem chart_apply_zero_neg_of_not_mem_closedBall
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ φ.source)
    (hx1 : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hB : φ '' (φ.source ∩ Metric.closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0}) : φ x 0 < 0 := by
  by_contra hneg
  have hmem : φ x ∈ φ.target ∩ {y | 0 ≤ y 0} := ⟨φ.map_source hx, not_lt.1 hneg⟩
  rw [← hB] at hmem
  obtain ⟨z, ⟨hzs, hz⟩, hzx⟩ := hmem
  exact hx1 (φ.injOn hzs hx hzx ▸ hz)

/-- A chart of `ℝ⁴` that carries the closed unit ball onto a half-space `y₀ ≥ 0` sends the unit
sphere into the hyperplane `y₀ = 0`. -/
theorem chart_apply_zero_eq_zero_of_mem_sphere
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))}
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ φ.source)
    (hp1 : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hB : φ '' (φ.source ∩ Metric.closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0}) : φ p 0 = 0 := by
  have hnorm : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp1
  refine le_antisymm ?_ ?_
  · have hsmul : ContinuousAt (fun t : ℝ => t • p) 1 :=
      (continuous_id.smul continuous_const).continuousAt
    have hp' : (1 : ℝ) • p ∈ φ.source := by simpa using hp
    have hcont : ContinuousAt (fun t : ℝ => φ (t • p) 0) 1 := by
      have h1 : ContinuousAt φ ((1 : ℝ) • p) := φ.continuousAt hp'
      have h2 : ContinuousAt (fun t : ℝ => φ (t • p)) 1 :=
        ContinuousAt.comp (f := fun t : ℝ => t • p) h1 hsmul
      exact (contDiff_coord_four 0).continuous.continuousAt.comp h2
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 1, φ (t • p) 0 ≤ 0 := by
      have hsrc : ∀ᶠ t : ℝ in 𝓝 1, t • p ∈ φ.source :=
        hsmul.eventually (φ.open_source.mem_nhds hp')
      filter_upwards [nhdsWithin_le_nhds hsrc, self_mem_nhdsWithin] with t ht ht1
      refine (chart_apply_zero_neg_of_not_mem_closedBall ht ?_ hB).le
      rw [mem_closedBall_zero_iff, norm_smul, hnorm, mul_one, Real.norm_eq_abs, not_le]
      exact lt_of_lt_of_le ht1 (le_abs_self t)
    have hlim : Filter.Tendsto (fun t : ℝ => φ (t • p) 0) (𝓝[>] 1) (𝓝 (φ p 0)) := by
      have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
      simpa using this
    exact le_of_tendsto hlim hev
  · have hmem : φ p ∈ φ.target ∩ {y | 0 ≤ y 0} := by
      rw [← hB]
      exact ⟨p, ⟨hp, Metric.sphere_subset_closedBall hp1⟩, rfl⟩
    exact hmem.2

end Knot
