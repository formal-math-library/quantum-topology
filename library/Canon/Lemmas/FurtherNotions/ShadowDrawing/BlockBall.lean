/-
A truncated tetrahedron is a ball.
-/
import Canon.Lemmas.Checks.TopManifold.Double
import Canon.Lemmas.FurtherNotions.ShadowDrawing.Ends
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Truncated tetrahedra as balls

## Main results

* `FurtherNotions.ShadowDrawing.exists_homeomorph_ball`: a truncated tetrahedron is a ball.
* `FurtherNotions.ShadowDrawing.isSubmanifold_range`: two of them that make up the 3-sphere are locally
  flat.
-/

noncomputable section

open Metric Set Topology

open FundamentalShadowLink (Block)

namespace FurtherNotions.ShadowDrawing

/-- A truncated tetrahedron is the closure of its interior. -/
theorem closure_core : closure core = range blockCoord := by
  refine subset_antisymm
    (closure_minimal core_subset (isCompact_range continuous_blockCoord).isClosed) ?_
  rintro _ ⟨p, rfl⟩
  -- the segment from the barycentre to the point
  let f : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    blockCoord p + t • (WithLp.toLp 2 (fun _ => 3 / 4) - blockCoord p)
  have hf : Continuous f := by fun_prop
  have h0 : f 0 = blockCoord p := by simp [f]
  have h1 : f '' Ioo 0 1 ⊆ core := by
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    let q : Fin 4 → ℝ := fun k => (1 - t) * p.1 k + t * (1 / 4)
    have hq : ∀ k, 0 < q k ∧ q k < 2 / 3 := fun k => by
      have h2 := mul_nonneg (sub_pos.2 ht').le (p.2.1 k).1
      have h3 := mul_le_mul_of_nonneg_left (p.2.1 k).2 (sub_pos.2 ht').le
      constructor <;> simp only [q] <;> linarith
    let r : Block := ⟨q, fun k => ⟨(hq k).1.le, (hq k).2.le⟩, by
      simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [p.2.2]
      simp⟩
    have h2 : f t = blockCoord r := by
      ext k
      show 3 * p.1 k.succ + t * (3 / 4 - 3 * p.1 k.succ) =
        3 * ((1 - t) * p.1 k.succ + t * (1 / 4))
      ring
    rw [h2]
    exact blockCoord_mem_core_iff.2 hq
  rw [← h0]
  refine closure_mono h1 (image_closure_subset_closure_image hf (mem_image_of_mem f ?_))
  rw [closure_Ioo zero_ne_one]
  exact left_mem_Icc.2 zero_le_one

/-- A truncated tetrahedron is a ball. -/
theorem exists_homeomorph_ball : ∃ h : Block ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
    ∀ p, ‖(h p : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔ ∃ k, p.1 k = 0 ∨ p.1 k = 2 / 3 := by
  let p₀ : Block := ⟨fun _ => 1 / 4, by norm_num, by simp⟩
  have hp₀ : blockCoord p₀ ∈ core := blockCoord_mem_core_iff.2 fun _ =>
    show (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 2 / 3 by norm_num
  obtain ⟨Φ, h1, h2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall convex_core
    ⟨_, isOpen_core.interior_eq.symm ▸ hp₀⟩
    (((isCompact_range continuous_blockCoord).isBounded).subset core_subset)
  rw [isOpen_core.interior_eq] at h1
  rw [closure_core] at h2
  have h3 : range (Φ ∘ blockCoord) = closedBall 0 1 := by rw [range_comp, h2]
  refine ⟨((Φ.continuous.comp continuous_blockCoord).isClosedEmbedding
    (Φ.injective.comp injective_blockCoord)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr h3), fun p => ?_⟩
  have h4 : Φ (blockCoord p) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := h3 ▸ ⟨p, rfl⟩
  have h5 : ‖Φ (blockCoord p)‖ < 1 ↔ ∀ k, 0 < p.1 k ∧ p.1 k < 2 / 3 := by
    rw [← mem_ball_zero_iff, ← h1, Φ.injective.mem_set_image, blockCoord_mem_core_iff]
  change ‖Φ (blockCoord p)‖ = 1 ↔ _
  rw [← not_iff_not, ← ne_eq, ← (mem_closedBall_zero_iff.1 h4).lt_iff_ne, h5]
  push Not
  exact forall_congr' fun k => and_congr (p.2.1 k).1.lt_iff_ne' (p.2.1 k).2.lt_iff_ne

/-- A half of the 3-sphere is locally flat. -/
theorem isSubmanifold_range {up down : C(Block, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hup : Function.Injective up) (hdown : Function.Injective down)
    (hc : range up ∪ range down = univ)
    (hR : ∀ p q, up p = down q ↔ p = q ∧ ∃ k, p.1 k = 0 ∨ p.1 k = 2 / 3) :
    TopManifold.IsSubmanifold 3 3 (range down) := by
  obtain ⟨b, hb⟩ := exists_homeomorph_ball
  have h1 : ∀ p, p ∈ TopManifold.boundary 3 Block ↔ ∃ k, p.1 k = 0 ∨ p.1 k = 2 / 3 := fun p => by
    rw [← TopManifold.preimage_boundary b, TopManifold.boundary_closedBall]
    exact hb p
  refine Checks.TopManifold.isSubmanifold_range_double (j₂ := up)
    (TopManifold.isTopologicalManifold_closedBall.of_homeomorph b.symm)
    ⟨down.continuous.isClosedEmbedding hdown, up.continuous.isClosedEmbedding hup,
      (union_comm _ _).trans hc, fun p q => ?_⟩
  rw [eq_comm, hR, h1, eq_comm (a := q)]
  exact and_congr_right fun h => by rw [h]

end FurtherNotions.ShadowDrawing
