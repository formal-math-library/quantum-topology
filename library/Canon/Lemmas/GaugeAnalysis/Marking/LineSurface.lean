/-
A line of space is no surface.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Canon.TopManifold.Submanifold

/-!
# A line is no surface

A disc less its centre is connected, but a line less a point is not.  So a line of space is near
none of its points a submanifold of dimension two.

## Main results

* `GaugeAnalysis.Marking.not_hasFlatChartAt_line`.
-/

open scoped Topology
open Set Metric

namespace GaugeAnalysis.Marking

/-- The first axis of space is near the origin no submanifold of dimension two. -/
theorem not_hasFlatChartAt_line :
    ¬ TopManifold.HasFlatChartAt 3 2 {x : EuclideanSpace ℝ (Fin 3) | x 1 = 0 ∧ x 2 = 0} 0 := by
  rintro ⟨Φ, h0, hΦ⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 Φ.open_target (Φ 0) (Φ.map_source h0)
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 3), x 2 = 0 → ‖x‖ = ‖(⟨x 0, x 1⟩ : ℂ)‖ := fun x hx => by
    rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
    simp [Fin.sum_univ_three, hx]
  have hl : ∀ x ∈ Φ.source, x 1 = 0 ∧ x 2 = 0 → Φ x 2 = 0 := fun x hx h => by
    have h : Φ x ∈ Φ.target ∩ TopManifold.coordPlane 3 2 := hΦ ▸ mem_image_of_mem _ ⟨hx, h⟩
    exact h.2 2 le_rfl
  have h02 := hl 0 h0 (by simp)
  -- the disc less its centre in polar coordinates, and the place on the line
  let d : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    (p.1 * Real.cos p.2) • .single 0 1 + (p.1 * Real.sin p.2) • .single 1 1
  have hd : ∀ p, 0 < p.1 → ‖d p‖ = p.1 := fun p hp => by
    rw [hnorm _ (by simp [d]), Complex.norm_eq_sqrt_sq_add_sq, ← Real.sqrt_sq hp.le]
    congr 1
    simp [d]
    linear_combination p.1 ^ 2 * Real.cos_sq_add_sin_sq p.2
  have ht : ∀ p ∈ Ioo 0 δ ×ˢ (univ : Set ℝ), Φ 0 + d p ∈ Φ.target := fun p hp =>
    hb (by simpa [hd p hp.1.1] using hp.1.2)
  have hg : ∀ p ∈ Ioo 0 δ ×ˢ (univ : Set ℝ), Φ.symm (Φ 0 + d p) 0 ≠ 0 := fun p hp h => by
    obtain ⟨x, hx, hxp⟩ := hΦ.superset ⟨ht p hp, fun i hi => by
      obtain rfl : i = 2 := Fin.ext (by simp; omega)
      simpa [d] using h02⟩
    rw [← hxp, Φ.left_inv hx.1] at h
    obtain rfl : x = 0 := by
      ext i
      fin_cases i
      exacts [h, hx.2.1, hx.2.2]
    have := hd p hp.1.1
    rw [left_eq_add.1 hxp, norm_zero] at this
    exact hp.1.1.ne this
  have hgc : ContinuousOn (fun p => Φ.symm (Φ 0 + d p) 0) (Ioo 0 δ ×ˢ (univ : Set ℝ)) :=
    (PiLp.continuous_apply 2 _ 0).comp_continuousOn
      (Φ.continuousOn_symm.comp (by fun_prop) ht)
  -- it takes both signs
  obtain ⟨ρ, hρ, hn⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (Φ.open_source.mem_nhds h0)
    ((Φ.continuousAt h0).preimage_mem_nhds (ball_mem_nhds _ hδ)))
  have key : ∀ r : ℝ, r ≠ 0 → |r| < ρ →
      ∃ p ∈ Ioo 0 δ ×ˢ (univ : Set ℝ), Φ.symm (Φ 0 + d p) 0 = r := fun r hr hrρ => by
    obtain ⟨hs, hsδ⟩ := hn (show EuclideanSpace.single (0 : Fin 3) r ∈ ball 0 ρ by simpa using hrρ)
    set x := EuclideanSpace.single (0 : Fin 3) r
    have hx2 := hl x hs (by simp [x])
    have hv : (Φ x - Φ 0) 2 = 0 := by simp [hx2, h02]
    set z : ℂ := ⟨(Φ x - Φ 0) 0, (Φ x - Φ 0) 1⟩ with hz
    have hdz : d (‖z‖, z.arg) = Φ x - Φ 0 := by
      ext i
      fin_cases i
      · simp [d, Complex.norm_mul_cos_arg, hz]
      · simp [d, Complex.norm_mul_sin_arg, hz]
      · simpa [d] using hv.symm
    refine ⟨(‖z‖, z.arg), ⟨⟨?_, ?_⟩, trivial⟩, ?_⟩
    · rw [← hnorm _ hv, norm_pos_iff, sub_ne_zero]
      exact fun h => hr (by simpa [x] using congrArg (fun y => y 0) (Φ.injOn hs h0 h))
    · rw [← hnorm _ hv, ← dist_eq_norm]
      exact hsδ
    · rw [hdz, add_sub_cancel, Φ.left_inv hs]
      simp [x]
  have hρ' : |ρ / 2| < ρ := by rw [abs_of_pos (half_pos hρ)]; exact half_lt_self hρ
  obtain ⟨p, hp, hpr⟩ := key (ρ / 2) (half_pos hρ).ne' hρ'
  obtain ⟨q, hq, hqr⟩ := key (-(ρ / 2)) (neg_ne_zero.2 (half_pos hρ).ne') (by rwa [abs_neg])
  obtain ⟨m, hm, h⟩ := (((convex_Ioo 0 δ).prod convex_univ).isPreconnected).intermediate_value hq hp
    hgc (show (0 : ℝ) ∈ Icc _ _ by rw [hpr, hqr]; constructor <;> linarith)
  exact hg m hm h

end GaugeAnalysis.Marking
