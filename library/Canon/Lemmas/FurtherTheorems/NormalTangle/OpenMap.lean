/-
Submersive maps of submanifolds are open.
-/
import Canon.Bordism.Higher.Submanifold
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Implicit

/-!
# Submersive maps are open

## Main results

* `HigherBord.IsSubmersiveOnAt.nhds_le_map`: a linear map that is submersive on a submanifold at a
  point takes all values near its value there, at points of the submanifold near the given one.
-/

open Set Filter Topology
open scoped ContDiff

namespace HigherBord

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {d : ℕ} {M : Set E}

/-- A linear map is open on a submanifold at the points where it is submersive. -/
theorem IsSubmersiveOnAt.nhds_le_map {p : E →ₗ[ℝ] G} {x : E} (h : IsSubmersiveOnAt d M p ⊤ x) :
    𝓝 (p x) ≤ map p (𝓝[M] x) := by
  obtain ⟨hx, c, F, -, ⟨hF, hs, U, hU, hxU, hM⟩, -, h⟩ := h
  have := FiniteDimensional.complete ℝ E
  have := FiniteDimensional.complete ℝ G
  let q := LinearMap.toContinuousLinearMap p
  have hd : HasStrictFDerivAt (fun y => (F y, q y)) ((fderiv ℝ F x).prod q) x :=
    (hF.contDiffAt.hasStrictFDerivAt (by simp)).prodMk q.hasStrictFDerivAt
  have hsurj : ((fderiv ℝ F x).prod q).range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun ⟨a, b⟩ => ?_
    obtain ⟨e, he⟩ := hs a
    obtain ⟨e', he', he''⟩ := h (b - p e) trivial
    exact ⟨e + e', by simp [q, he, he', he'']⟩
  have h0 : F x = 0 := (hM.le ⟨hx, hxU⟩).1
  intro S hS
  obtain ⟨V, hV, hVS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (mem_map.1 hS)
  have hn : (fun y => (F y, q y)) '' (U ∩ V) ∈ 𝓝 ((0 : Fin c → ℝ), p x) := by
    rw [← h0]
    exact (hd.map_nhds_eq_of_surj hsurj).ge (image_mem_map (inter_mem (hU.mem_nhds hxU) hV))
  filter_upwards [(Continuous.prodMk_right (0 : Fin c → ℝ)).continuousAt.preimage_mem_nhds hn]
    with w ⟨y, hy, hy'⟩
  obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 hy'
  exact hVS ⟨hy.2, (hM.ge ⟨h1, hy.1⟩).1⟩

end HigherBord
