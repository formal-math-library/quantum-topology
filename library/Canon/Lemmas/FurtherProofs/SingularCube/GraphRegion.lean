/-
The graphs of a cube run through the places where its pictures do not change.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Changes

/-!
# The graphs of a cube and the surface of its changes

The link with the pictures `v` lies in the surface of all changes along the graph of a function.
Near this graph the surface does not depend on the time.

## Main results

* `FurtherProofs.SingularCube.IsSaddleCube.exists_graphs_of_steps`: the steps of the graphs round
  the balls are given.
* `FurtherProofs.SingularCube.IsSaddleCube.exists_graphs`
-/

open Set Metric Filter
open scoped ContDiff Interval Manifold Topology

namespace FurtherProofs.SingularCube

variable {N m : ℕ} {v : Fin N → Fin (m + 1)} {i : Fin N}

/-- Near the level of a link the ball shows the picture of the link. -/
theorem mem_restTimes {s : ℝ} (hs : |s - innerLevel v i| ≤ 3) : s ∈ restTimes i (v i) := by
  have h := abs_le.1 hs
  exact fun j => ⟨fun hj => by linarith [eventTime_add_ten_le hj],
    fun hj => by linarith [innerLevel_add_nine_le hj]⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : (Fin N → Fin 3) → Set Y} {φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y}

/-- The graphs of a cube whose steps round the balls are given by the functions `s i`. -/
theorem IsSaddleCube.exists_graphs_of_steps (h : IsSaddleCube L φ)
    {s : Fin N → C^∞⟮𝓡 3, Y; 𝓘(ℝ), ℝ⟯} (hs : ∀ i y, s i y ∈ Icc (0 : ℝ) 1)
    (hs0 : ∀ i, ∀ᶠ y in 𝓝ˢ (φ i '' ball 0 (3 / 2))ᶜ, s i y = 0)
    (hs1 : ∀ i, ∀ᶠ y in 𝓝ˢ (φ i '' closedBall 0 1), s i y = 1) :
    ∃ f : (Fin N → Fin (m + 1)) → C^∞⟮𝓡 3, Y; 𝓘(ℝ), ℝ⟯,
      (∀ v p, |p.1 - f v p.2| ≤ 3 → p ∈ stillRegion φ v) ∧
      (∀ v, ∀ᶠ y in 𝓝ˢ (⋃ i, φ i '' ball 0 (3 / 2))ᶜ, f v y = outerLevel v) ∧
      (∀ v i, ∀ᶠ y in 𝓝ˢ (φ i '' closedBall 0 1), f v y = innerLevel v i) ∧
      (∀ v i, ∀ y ∈ φ i '' ball 0 (3 / 2),
        f v y = outerLevel v + s i y * (innerLevel v i - outerLevel v)) ∧
      ∀ v w, w < v → ∀ y, f v y + 2 ≤ f w y := by
  obtain ⟨f, h1, h2, h3, h4⟩ := SingularCube.exists_graphs (𝓡 3) hs hs0 hs1
    (fun i => (h.isLocalDiffeomorph i).isOpenMap _ (isOpen_ball (x := 0) (ε := 3 / 2)))
    (fun i => image_mono (closedBall_subset_ball (by norm_num))) fun i j hij =>
      (h.disjoint hij).mono (image_mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num)))) (image_mono (ball_subset_closedBall.trans
          (closedBall_subset_closedBall (by norm_num))))
  refine ⟨f, fun v p hp i hi => mem_restTimes ?_, h1, h2, h3, h4⟩
  rwa [← (h2 v i).self_of_nhdsSet _ hi]

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [NormalSpace Y] [SigmaCompactSpace Y]

/-- **The graphs of a cube.** -/
theorem IsSaddleCube.exists_graphs (h : IsSaddleCube L φ) :
    ∃ f : (Fin N → Fin (m + 1)) → C^∞⟮𝓡 3, Y; 𝓘(ℝ), ℝ⟯,
      (∀ v p, |p.1 - f v p.2| ≤ 3 → p ∈ stillRegion φ v) ∧
      (∀ v, ∀ᶠ y in 𝓝ˢ (⋃ i, φ i '' ball 0 (3 / 2))ᶜ, f v y = outerLevel v) ∧
      (∀ v i, ∀ᶠ y in 𝓝ˢ (φ i '' closedBall 0 1), f v y = innerLevel v i) ∧
      (∀ v i, ∀ y ∈ φ i '' ball 0 (3 / 2), f v y ∈ [[outerLevel v, innerLevel v i]]) ∧
      ∀ v w, w < v → ∀ y, f v y + 2 ≤ f w y := by
  choose s hs0 hs1 hs using fun i => exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    ((h.isLocalDiffeomorph i).isOpenMap _ (isOpen_ball (x := 0) (ε := 3 / 2))).isClosed_compl
    (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).image
      (h.isLocalDiffeomorph i).contMDiff.continuous).isClosed)
    (disjoint_compl_left_iff_subset.2 (image_mono (closedBall_subset_ball (by norm_num))))
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := h.exists_graphs_of_steps hs hs0 hs1
  refine ⟨f, h1, h2, h3, fun v i y hy => ?_, h5⟩
  rw [h4 v i y hy]
  exact (convex_uIcc _ _).add_smul_sub_mem left_mem_uIcc right_mem_uIcc (hs i y)

end FurtherProofs.SingularCube
