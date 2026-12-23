/-
Integer cocycles that count turns about points of a surface with boundary.
-/
import Canon.Lemmas.EulerStructure.Correspondence.EmbeddedBall
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.TurnCocycles
import Mathlib.Analysis.Complex.Convex

/-!
# Cocycles that count turns in a surface with boundary

A cut from a point to the boundary of a surface gives a cocycle that counts the turns about the
point and is trivial at the ends of the surface.

## Main results

* `FurtherNotions.TurnCocycle.exists_hasTurns_of_boundary`
* `FurtherNotions.TurnCocycle.HasTurns.of_mem_connectedComponent`
-/

open Set Topology Filter Complex
open scoped Real Manifold ContDiff

namespace FurtherNotions.TurnCocycle

variable {M : Type*} [TopologicalSpace M]

/-- A half-disc at a boundary point. -/
theorem exists_halfDisc [ChartedSpace (EuclideanHalfSpace 2) M] {y : M}
    (hy : y ∈ (𝓡∂ 2).boundary M) : ∃ r > 0, ∃ g : ({z | 0 ≤ z.re} ∩ Metric.ball 0 r : Set ℂ) → M,
      IsOpenEmbedding g ∧ ∀ z, z.1 = 0 → g z = y := by
  let e := chartAt (EuclideanHalfSpace 2) y
  have h0 : (e y).1 0 = 0 := by
    have h1 : extChartAt (𝓡∂ 2) y y ∈ frontier (range (𝓡∂ 2)) := hy
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h1
    exact h1.symm
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 e.open_target
  have hyU : (e y).1 ∈ U := by
    show e y ∈ Subtype.val ⁻¹' U
    rw [hUe]
    exact e.map_source (mem_chart_source _ y)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU _ hyU
  let L := Complex.orthonormalBasisOneI.repr
  have hL : ∀ z, L z 0 = z.re := fun z => by simp [L]
  let j : ({z | 0 ≤ z.re} ∩ Metric.ball 0 r : Set ℂ) → EuclideanHalfSpace 2 := fun z =>
    ⟨L z + (e y).1, by
      show 0 ≤ L z 0 + (e y).1 0
      rw [hL, h0, add_zero]
      exact z.2.1⟩
  have hjn : ∀ z, (j z).1 ∈ Metric.ball (e y).1 r := fun z => mem_ball_iff_norm.2 <| by
    rw [show (j z).1 - (e y).1 = L z from add_sub_cancel_right _ _, L.norm_map]
    exact mem_ball_zero_iff.1 z.2.2
  have hjr : range j = Subtype.val ⁻¹' Metric.ball (e y).1 r := by
    refine Subset.antisymm ?_ fun x hx => ⟨⟨L.symm (x.1 - (e y).1), ?_, ?_⟩,
      Subtype.ext (by simp [j])⟩
    · rintro _ ⟨z, rfl⟩
      exact hjn z
    · rw [mem_ofPred_eq, ← hL, L.apply_symm_apply]
      show 0 ≤ x.1 0 - (e y).1 0
      rw [h0, sub_zero]
      exact x.2
    · rw [mem_ball_zero_iff, L.symm.norm_map]
      exact mem_ball_iff_norm.1 hx
  have hj : IsOpenEmbedding j :=
    ⟨.of_comp (Continuous.subtype_mk (by fun_prop) _) continuous_subtype_val
      ((L.toHomeomorph.trans (Homeomorph.addRight (e y).1)).isEmbedding.comp .subtypeVal),
      hjr ▸ Metric.isOpen_ball.preimage continuous_subtype_val⟩
  have hjt : ∀ z, j z ∈ e.target := fun z => hUe ▸ hball (hjn z)
  refine ⟨r, hr, e.symm ∘ j, ?_, fun z hz => ?_⟩
  · have h1 : IsOpenEmbedding (codRestrict j e.target hjt) :=
      .of_comp _ e.open_target.isOpenEmbedding_subtypeVal hj
    exact e.symm.isOpenEmbedding_restrict.comp h1
  · have h1 : j z = e y := Subtype.ext (by simp [j, hz])
    rw [Function.comp, h1, e.left_inv (mem_chart_source _ y)]

/-- Near a boundary point, there is a cocycle that counts the turns about a point. -/
theorem exists_hasTurns_of_boundary [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
    {l : Filter M} (hl : l ≤ cocompact M) {y : M} (hy : y ∈ (𝓡∂ 2).boundary M) :
    ∃ x ∈ connectedComponent y, HasTurns l x := by
  obtain ⟨r, hr, g, hg, hg0⟩ := exists_halfDisc hy
  have hp : ((r / 2 : ℝ) : ℂ) ∈ {z : ℂ | 0 < z.re} ∩ Metric.ball 0 r :=
    ⟨by simpa using hr, by simpa [abs_of_pos hr] using hr⟩
  have hpN := mem_of_superset (((isOpen_lt continuous_const continuous_re).inter
    Metric.isOpen_ball).mem_nhds hp)
    (inter_subset_inter_left _ (ofPred_subset_ofPred.2 fun _ => le_of_lt))
  have hK : IsCompact (g '' {z | ‖z.1‖ ≤ r / 2}) := by
    refine (Subtype.isCompact_iff.2 ?_).image hg.continuous
    convert (isCompact_closedBall (0 : ℂ) (r / 2)).inter_left (isClosed_le continuous_const
      continuous_re : IsClosed {z : ℂ | 0 ≤ z.re})
    ext z
    simp only [mem_image, mem_inter_iff, mem_closedBall_zero_iff, mem_ofPred_eq]
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨z.2.1, hz⟩, fun hz =>
      ⟨⟨z, hz.1, mem_ball_zero_iff.2 (hz.2.trans_lt (half_lt_self hr))⟩, hz.2, rfl⟩⟩
  obtain ⟨d, Θ, hd, hdp, hΘ, -, hΘ0⟩ := exists_countsTurns_of_ray hg
    (p := ⟨_, mem_of_mem_nhds hpN⟩) hpN (ofReal_ne_zero.2 (half_pos hr).ne') hK.isClosed
    fun z s hs hz => by
      have h1 : z.1 = ((1 - s) * (r / 2) : ℝ) := by
        rw [hz]
        push_cast
        ring
      have h2 : 0 ≤ z.1.re := z.2.1
      rw [h1, ofReal_re] at h2
      rw [mem_ofPred_eq, h1, norm_real, Real.norm_of_nonneg h2]
      nlinarith
  have : PreconnectedSpace ({z | 0 ≤ z.re} ∩ Metric.ball 0 r : Set ℂ) :=
    isPreconnected_iff_preconnectedSpace.1
      ((convex_halfSpace_re_ge 0).inter (convex_ball 0 r)).isPreconnected
  exact ⟨_, (isPreconnected_range hg.continuous).subset_connectedComponent
    ⟨⟨0, by simpa using hr⟩, hg0 _ rfl⟩ ⟨_, rfl⟩, d, Θ, hd, hdp, hΘ, _,
    hl hK.compl_mem_cocompact, not_not.2 ⟨_, by simp [abs_of_pos hr], rfl⟩, hΘ0⟩

/-- The points of a component with charts in the plane. -/
theorem HasTurns.of_mem_connectedComponent [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M] {l : Filter M} (hl : l ≤ cocompact M) {x y : M} (h : HasTurns l x)
    (hy : y ∈ connectedComponent x) {c : ℂ → M} (hc : IsOpenEmbedding c) (hcy : c 0 = y) :
    HasTurns l y := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) M
  have : IsManifold (𝓡∂ 2) 1 M := .of_le (n := ∞) (by simp)
  have hT := EulerVect.isPreconnected_inter_interior (I := 𝓡∂ 2)
    (isOpen_connectedComponent (x := x)) isPreconnected_connectedComponent
  have hS : IsPreconnected (connectedComponent x ∩
      {z | ∃ c : ℂ → M, IsOpenEmbedding c ∧ c 0 = z}) := by
    refine hT.subset_closure (fun z hz => ⟨hz.1, ?_⟩) (inter_subset_left.trans
      ((ModelWithCorners.dense_interior (I := 𝓡∂ 2)).open_subset_closure_inter
        isOpen_connectedComponent))
    obtain ⟨e, hez, he0, -, het, -⟩ := Manifold.exists_openPartialHomeomorph_of_isInteriorPoint
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv hz.2 univ_mem
    exact ⟨e.symm, e.symm.isOpenEmbedding het, he0 ▸ e.left_inv hez⟩
  obtain ⟨d, Φ, hd, hdx, h'⟩ := h
  exact HasTurns.of_isPreconnected hl hS (fun z hz => hz.2) ⟨mem_connectedComponent, d, hd, hdx⟩
    ⟨hy, c, hc, hcy⟩ ⟨d, Φ, hd, hdx, h'⟩

end FurtherNotions.TurnCocycle
