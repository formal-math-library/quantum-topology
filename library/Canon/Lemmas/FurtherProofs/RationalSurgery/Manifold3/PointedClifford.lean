/-
The standard diagram of genus one of the three-sphere as a pointed Heegaard diagram: its one
region is a square.
-/
import Canon.Lemmas.HeegaardFloer.CliffordTorus
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram

/-!
# The standard pointed diagram of genus one of the three-sphere

On the Clifford torus of the unit sphere of `ℂ × ℂ` the lower circle `u ↦ (u / √2, 1 / √2)` and
the upper circle `u ↦ (1 / √2, u / √2)` cross once. Their complement in the torus is one
region, an open disc all four corners of which lie at the crossing: a square.

## Main results

* `Manifold3.isCrossingChart_cliffordChart`: the angle coordinates are a crossing chart.
-/

open Set Topology Metric Complex HeegaardFloer

namespace FurtherProofs.RationalSurgery.Manifold3

open _root_.Manifold3

variable {α β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}

/-- In angle coordinates the lower circle is the line `z.im = 0`. -/
theorem cliffordPoint_mem_circleSet_lower
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2)) {z : ℂ}
    (hz : |z.im| < 2 * Real.pi) : cliffordPoint z ∈ circleSet α ↔ z.im = 0 := by
  rw [circleSet_eq_range_uncurry]
  exact cliffordPoint_mem_range_lower hα hz

/-- In angle coordinates the upper circle is the line `z.re = 0`. -/
theorem cliffordPoint_mem_circleSet_upper
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) {z : ℂ}
    (hz : |z.re| < 2 * Real.pi) : cliffordPoint z ∈ circleSet β ↔ z.re = 0 := by
  rw [circleSet_eq_range_uncurry]
  exact cliffordPoint_mem_range_upper hβ hz

/-- The angle coordinates around the crossing point are a crossing chart of the two circles. -/
theorem isCrossingChart_cliffordChart
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) :
    IsCrossingChart
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
      (circleSet α) (circleSet β) (cliffordPoint 0) cliffordChart := by
  have hpi := Real.two_le_pi
  refine ⟨cliffordChart_target, cliffordChart_symm_apply 0, fun z hz => ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  rw [cliffordChart_symm_apply]
  exact ⟨cliffordPoint_mem_circleSet_lower hα (by linarith [abs_im_le_norm z]),
    cliffordPoint_mem_circleSet_upper hβ (by linarith [abs_re_le_norm z])⟩

/-- The two circles meet exactly in the point of angles zero. -/
theorem circleSet_inter_circleSet_clifford
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) :
    circleSet α ∩ circleSet β = {cliffordPoint 0} := by
  have hpi := Real.pi_pos
  ext p
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨hA, hB⟩
    obtain ⟨i, u, rfl⟩ := mem_circleSet.1 hA
    obtain ⟨j, v, hv⟩ := mem_circleSet.1 hB
    obtain ⟨rfl, -⟩ := (clifford_lower_eq_upper_iff 1 1 hα hβ i j u v).1 hv.symm
    refine Subtype.ext ?_
    rw [hα]
    refine Prod.ext ?_ ?_
    · rw [cliffordPoint_fst]
      simp
    · rw [cliffordPoint_snd]
      simp
  · rintro rfl
    exact ⟨(cliffordPoint_mem_circleSet_lower hα (by simp [hpi])).2 rfl,
      (cliffordPoint_mem_circleSet_upper hβ (by simp [hpi])).2 rfl⟩

end FurtherProofs.RationalSurgery.Manifold3
