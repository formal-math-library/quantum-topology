/-
The coordinates of a neck, and the inverse of its projection.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Neck

/-!
# Coordinates of a neck

The coordinates of a neck of a three-manifold are those of a smooth chart, its middle sphere is
closed, and off it the manifold corresponds smoothly to the manifold without the centres of the two
balls.

## Main results

* `FurtherProofs.RibbonDiagrams.IsNeck.exists_coordinates`: a time and a direction near a point of
  the neck.
* `FurtherProofs.RibbonDiagrams.IsNeck.exists_smoothInverse`: the inverse off the centres.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace FurtherProofs.RibbonDiagrams.IsNeck

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {i : N → M}
  {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N} {b : Bool → EuclideanSpace ℝ (Fin 3) → M}

/-- The coordinates of the neck are smooth at its points. -/
theorem contMDiffAt (h : IsNeck i G b) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ G (s, v) :=
  h.contMDiffOn_neck.contMDiffAt (prod_mem_nhds (isOpen_Ioo.mem_nhds hs) univ_mem)

/-- The coordinates of the neck are those of a smooth chart. -/
theorem isLocalDiffeomorphAt [IsManifold (𝓡 3) ∞ N] (h : IsNeck i G b) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ G (s, v) := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ (h.bijective_mfderiv_neck _ ⟨hs, mem_univ v⟩)
  filter_upwards [prod_mem_nhds (isOpen_Ioo.mem_nhds hs) univ_mem] with q hq
  exact h.contMDiffAt hq.1 q.2

/-- Near a point of the neck its coordinates are smooth functions. -/
theorem exists_coordinates [IsManifold (𝓡 3) ∞ N] (h : IsNeck i G b) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ p : N → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ContMDiffAt (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ p (G (s, v)) ∧ ∀ᶠ q in 𝓝 (s, v), p (G q) = q := by
  obtain ⟨Φ, hΦ, hG⟩ := h.isLocalDiffeomorphAt hs v
  refine ⟨Φ.symm, Φ.contMDiffOn_invFun.contMDiffAt
    (Φ.open_target.mem_nhds (hG hΦ ▸ Φ.map_source hΦ)), ?_⟩
  filter_upwards [Φ.open_source.mem_nhds hΦ] with q hq
  exact (congrArg Φ.symm (hG hq)).trans (Φ.left_inv hq)

/-- The middle sphere of a neck is closed. -/
theorem isClosed_middle [T2Space N] (h : IsNeck i G b) : IsClosed (G '' ({0} ×ˢ univ)) :=
  ((isCompact_singleton.prod isCompact_univ).image_of_continuousOn
    (h.contMDiffOn_neck.continuousOn.mono (prod_mono (by simp) le_rfl))).isClosed

/-- The points of a neck at a time other than zero are off its middle sphere. -/
theorem notMem_middle (h : IsNeck i G b) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (h0 : s ≠ 0)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : G (s, v) ∉ G '' ({0} ×ˢ univ) := by
  rintro ⟨⟨t, w⟩, ⟨rfl, -⟩, e⟩
  exact h0 (congrArg Prod.fst (h.injOn_neck ⟨by simp, mem_univ w⟩ ⟨hs, mem_univ v⟩ e)).symm

/-- Off the centres of the balls the points of a manifold correspond smoothly to those of the
manifold completed by a neck off its middle sphere. -/
theorem exists_smoothInverse [T2Space N] (h : IsNeck i G b) :
    ∃ k : M → N, (∀ x ∉ range fun c => b c 0,
        ContMDiffAt (𝓡 3) (𝓡 3) ∞ k x ∧ k x ∉ G '' ({0} ×ˢ univ) ∧ i (k x) = x) ∧
      ∀ y ∉ G '' ({0} ×ˢ univ), i y ∉ (range fun c => b c 0) ∧ k (i y) = y := by
  have : Nonempty N := ⟨G (0, ⟨EuclideanSpace.single 0 1, by simp⟩)⟩
  have hj : ∀ x ∉ range fun c => b c 0, x ∈ i '' (G '' ({0} ×ˢ univ))ᶜ := fun x hx =>
    h.image_compl ▸ hx
  have hinv := h.injOn_compl.leftInvOn_invFunOn
  refine ⟨invFunOn i (G '' ({0} ×ˢ univ))ᶜ, fun x hx =>
    ⟨?_, invFunOn_mem (hj x hx), invFunOn_eq (hj x hx)⟩, fun y hy =>
      ⟨(h.image_compl ▸ mem_image_of_mem i hy : i y ∈ (range fun c => b c 0)ᶜ), hinv hy⟩⟩
  obtain ⟨y, hy, rfl⟩ := hj x hx
  obtain ⟨Φ, hyΦ, hΦ⟩ := h.isLocalDiffeomorphOn ⟨y, hy⟩
  have ht : i y ∈ Φ.target := hΦ hyΦ ▸ Φ.map_source hyΦ
  have hsymm : ContMDiffAt (𝓡 3) (𝓡 3) ∞ Φ.symm (i y) :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds ht)
  refine hsymm.congr_of_eventuallyEq ?_
  have e : Φ.symm (i y) = y := by rw [hΦ hyΦ]; exact Φ.left_inv hyΦ
  have hmem := h.isClosed_middle.isOpen_compl.mem_nhds hy
  rw [← e] at hmem
  filter_upwards [Φ.open_target.mem_nhds ht, hsymm.continuousAt.preimage_mem_nhds hmem]
    with x hx hx'
  have hix : i (Φ.symm x) = x := (hΦ (Φ.map_target hx)).trans (Φ.right_inv hx)
  conv_lhs => rw [← hix]
  exact hinv hx'

end FurtherProofs.RibbonDiagrams.IsNeck
