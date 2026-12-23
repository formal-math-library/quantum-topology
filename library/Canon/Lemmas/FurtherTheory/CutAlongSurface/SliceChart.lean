/-
Charts in which a surface is a slice, and their sides.
-/
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.Manifold.HalfSpaceEmbedding
import Canon.Lemmas.TopManifold.Basic
import Canon.TopManifold.Submanifold

/-!
# Slice charts of a surface

A slice chart of a subset `S` of a space is a chart to the product of the closed half-plane with
the line in which `S` is the slice over `0`.  Every point of a 3-manifold has one when `S` is a
proper surface.

## Main definitions

* `FurtherTheory.IsSliceChart S e`: `e` is a slice chart of `S`.
* `FurtherTheory.chartAbove e`: the side of a chart on which the last coordinate is positive.
-/

open Set Filter Topology TopManifold

noncomputable section

namespace FurtherTheory

variable {M : Type*} [TopologicalSpace M] {S : Set M}
  {e : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ)}

/-- In the chart `e` to the product of the closed half-plane with the line the subset `S` is the
slice over `0`. -/
def IsSliceChart (S : Set M) (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ)) : Prop :=
  ∀ x ∈ e.source, x ∈ S ↔ (e x).2 = 0

/-- The part of the domain of a chart where the last coordinate is positive. -/
def chartAbove (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ)) : Set M :=
  e.source ∩ e ⁻¹' {z | 0 < z.2}

/-- The chart with the sign of the last coordinate changed. -/
def chartFlip (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ)) :
    OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ) :=
  e.transHomeomorph ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ))

@[simp] theorem chartFlip_source : (chartFlip e).source = e.source := rfl

@[simp] theorem chartFlip_apply_snd (x : M) : (chartFlip e x).2 = -(e x).2 := rfl

/-- Changing the sign keeps the subset the slice over `0`. -/
theorem IsSliceChart.flip (he : IsSliceChart S e) : IsSliceChart S (chartFlip e) := fun x hx => by
  rw [he x hx, chartFlip_apply_snd, neg_eq_zero]

/-- The side of a chart is open. -/
theorem isOpen_chartAbove : IsOpen (chartAbove e) :=
  e.isOpen_inter_preimage (isOpen_lt continuous_const continuous_snd)

/-- The side of a slice chart does not meet the subset. -/
theorem IsSliceChart.notMem (he : IsSliceChart S e) {x : M} (hx : x ∈ chartAbove e) : x ∉ S :=
  fun h => hx.2.out.ne' ((he x hx.1).1 h)

/-- Near a point whose last coordinate is not negative every neighbourhood contains a connected
piece of the side that is a neighbourhood within the side. -/
theorem exists_isPreconnected_chartAbove {y : M} (hy : y ∈ e.source) (h0 : 0 ≤ (e y).2) {O : Set M}
    (hO : O ∈ 𝓝 y) : ∃ C, C.Nonempty ∧ IsPreconnected C ∧ C ⊆ O ∩ chartAbove e ∧
      C ∈ 𝓝[chartAbove e] y := by
  have hG : e.target ∩ e.symm ⁻¹' interior O ∈ 𝓝 (e y) :=
    (e.isOpen_inter_preimage_symm isOpen_interior).mem_nhds ⟨e.map_source hy, by
      rw [mem_preimage, e.left_inv hy]
      exact mem_interior_iff_mem_nhds.2 hO⟩
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hG
  change V ∈ 𝓝 (e y).2 at hV
  obtain ⟨N, ⟨hN, hNc⟩, hNU⟩ :=
    (LocallyPathConnectedSpace.path_connected_basis (e y).1).mem_iff.1 hU
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
  have hIoo : Ioo (max ((e y).2 - δ) 0) ((e y).2 + δ) ⊆ V := fun r hr => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(max_lt_iff.1 hr.1).1], by linarith [hr.2]⟩)
  let B : Set (EuclideanHalfSpace 2 × ℝ) := N ×ˢ Ioo (max ((e y).2 - δ) 0) ((e y).2 + δ)
  have hB : B ⊆ e.target ∩ e.symm ⁻¹' interior O := (prod_mono hNU hIoo).trans hUV
  refine ⟨e.symm '' B, ?_, ?_, ?_, ?_⟩
  · exact Nonempty.image _ (hNc.nonempty.prod (nonempty_Ioo.2 (max_lt (by linarith) (by linarith))))
  · exact (hNc.isConnected.isPreconnected.prod isPreconnected_Ioo).image _
      (e.continuousOn_symm.mono fun z hz => (hB hz).1)
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨interior_subset (hB hz).2, e.map_target (hB hz).1, ?_⟩
    rw [mem_preimage, e.right_inv (hB hz).1]
    exact (max_lt_iff.1 hz.2.1).2
  · refine mem_nhdsWithin.2 ⟨e.source ∩ e ⁻¹' (interior N ×ˢ Metric.ball (e y).2 δ),
      e.isOpen_inter_preimage (isOpen_interior.prod Metric.isOpen_ball),
      ⟨hy, mem_interior_iff_mem_nhds.2 hN, Metric.mem_ball_self hδ⟩, ?_⟩
    rintro x ⟨⟨hx, hx1, hx2⟩, -, hx3⟩
    have hx4 := abs_lt.1 (Real.dist_eq _ _ ▸ Metric.mem_ball.1 hx2)
    exact ⟨e x, ⟨interior_subset hx1, max_lt (by linarith [hx4.1]) hx3, by linarith [hx4.2]⟩,
      e.left_inv hx⟩

/-- The closed half-space as the product of the closed half-plane with the line. -/
def splitLast : EuclideanHalfSpace 3 ≃ₜ EuclideanHalfSpace 2 × ℝ :=
  (halfSpaceAppend 2 1).symm.trans ((Homeomorph.refl _).prodCongr realEuclidean.symm)

/-- The second component is the last coordinate. -/
theorem splitLast_snd (z : EuclideanHalfSpace 3) : (splitLast z).2 = z.1 2 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (halfSpaceAppend 2 1).surjective z
  show realEuclidean.symm ((halfSpaceAppend 2 1).symm (halfSpaceAppend 2 1 (a, b))).2 = _
  rw [Homeomorph.symm_apply_apply, halfSpaceAppend_val]
  rfl

/-- A point is in the coordinate plane of dimension two when its last coordinate vanishes. -/
theorem mem_coordPlane_three_two_iff (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ coordPlane 3 2 ↔ v 2 = 0 := by
  refine ⟨fun h => h 2 le_rfl, fun h i hi => ?_⟩
  obtain rfl : i = 2 := by
    have := i.2
    exact Fin.ext (show (i : ℕ) = 2 by omega)
  exact h

/-- A point off a closed subset of a 3-manifold has a slice chart that does not meet the subset. -/
theorem exists_isSliceChart_of_notMem (hM : IsTopologicalManifold 3 M) (hS : IsClosed S) {y : M}
    (hy : y ∉ S) : ∃ e, IsSliceChart S e ∧ y ∈ e.source := by
  obtain ⟨Φ, hΦ⟩ := hM.exists_halfSpace_chart y
  let e := Φ.transHomeomorph (splitLast.trans
    ((Homeomorph.refl _).prodCongr (Homeomorph.addRight (1 - (splitLast (Φ y)).2))))
  have hW : IsOpen (Sᶜ ∩ chartAbove e) := hS.isOpen_compl.inter isOpen_chartAbove
  have hyW : y ∈ Sᶜ ∩ chartAbove e := ⟨hy, hΦ, by
    show 0 < (splitLast (Φ y)).2 + (1 - (splitLast (Φ y)).2)
    linarith⟩
  exact ⟨e.restrOpen _ hW, fun x hx => iff_of_false hx.2.1 hx.2.2.2.out.ne', ⟨hΦ, hyW⟩⟩

/-- **Every point of a 3-manifold has a slice chart of a proper surface.** -/
theorem exists_isSliceChart (hM : IsTopologicalManifold 3 M) (hS : IsProperSubmanifold 3 2 S)
    (y : M) : ∃ e, IsSliceChart S e ∧ y ∈ e.source := by
  by_cases hy : y ∈ S
  · rcases hS.2.2 y hy with ⟨Φ, hΦ, himg⟩ | ⟨-, Φ, hΦ, -, himg⟩
    · refine ⟨(Φ.trans (EuclideanHalfSpace.expChart 3)).transHomeomorph splitLast, fun x hx => ?_,
        ⟨hΦ, mem_univ _⟩⟩
      have hx' : x ∈ Φ.source := hx.1
      show _ ↔ (splitLast (EuclideanHalfSpace.expChart 3 (Φ x))).2 = 0
      rw [splitLast_snd]
      show _ ↔ Φ x 2 = 0
      rw [← mem_coordPlane_three_two_iff]
      refine ⟨fun h => (himg.subset (mem_image_of_mem Φ ⟨hx', h⟩)).2, fun h => ?_⟩
      obtain ⟨w, hw, hwx⟩ := himg.superset ⟨Φ.map_source hx', h⟩
      exact Φ.injOn hw.1 hx' hwx ▸ hw.2
    · refine ⟨Φ.transHomeomorph splitLast, fun x hx => ?_, hΦ⟩
      have hx' : x ∈ Φ.source := hx
      show _ ↔ (splitLast (Φ x)).2 = 0
      rw [splitLast_snd, ← mem_coordPlane_three_two_iff]
      refine ⟨fun h => (himg.subset (mem_image_of_mem Φ ⟨hx', h⟩)).2, fun h => ?_⟩
      obtain ⟨w, hw, hwx⟩ := himg.superset ⟨Φ.map_source hx', h⟩
      exact Φ.injOn hw.1 hx' hwx ▸ hw.2
  · exact exists_isSliceChart_of_notMem hM hS.2.1 hy

end FurtherTheory
