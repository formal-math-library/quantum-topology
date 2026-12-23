/-
Patches and components of a regular zero set.
-/
import Canon.Lemmas.Manifold.RegularLevelTube.LevelSet
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Patches of a regular zero set

A regular zero set in a manifold is covered by relatively open patches homeomorphic to a vector
space.  Hence its components are relatively open.

## Main results

* `HandleCalculus.Gompf.exists_patch`: the patches.
* `HandleCalculus.Gompf.exists_isOpen_component`: the components.
* `HandleCalculus.Gompf.exists_arc_component`: in dimension one the patches are arcs.
-/

open Set Metric Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {j k : ℕ} {f : Fin j → M → ℝ}

/-- A regular zero set is covered by relatively open patches homeomorphic to a vector space. -/
theorem exists_patch (h : IsRegularZeroSet I k f) {x : M} (hx : x ∈ zeroSet f) :
    ∃ g : EuclideanSpace ℝ (Fin k) → M, IsEmbedding g ∧ x ∈ range g ∧
      ∃ G, IsOpen G ∧ range g = zeroSet f ∩ G := by
  obtain ⟨d⟩ := h.nonempty_zeroSetChart ⟨x, hx⟩
  have hxs : (⟨x, hx⟩ : zeroSet f) ∈ d.chart.source := d.mem_source
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 d.chart.open_target _ (d.chart.map_source hxs)
  let e := (OpenPartialHomeomorph.univBall (d.chart ⟨x, hx⟩) r).trans d.chart.symm
  have he : e.source = univ := by
    refine univ_subset_iff.1 fun z _ => ?_
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.univBall_source]
    refine ⟨mem_univ z, hrt ?_⟩
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    exact OpenPartialHomeomorph.map_source _ (by simp)
  have hemb : IsOpenEmbedding e := e.isOpenEmbedding he
  obtain ⟨G, hG, hGe⟩ := isOpen_induced_iff.1 hemb.isOpen_range
  refine ⟨(↑) ∘ e, IsEmbedding.subtypeVal.comp hemb.isEmbedding, ⟨0, ?_⟩, G, hG, ?_⟩
  · have h1 : e 0 = ⟨x, hx⟩ := by
      show d.chart.symm (OpenPartialHomeomorph.univBall (d.chart ⟨x, hx⟩) r 0) = _
      rw [OpenPartialHomeomorph.univBall_apply_zero, d.chart.left_inv hxs]
    exact congrArg Subtype.val h1
  · rw [range_comp, ← hGe, Subtype.image_preimage_coe]

/-- The components of a regular zero set are relatively open. -/
theorem exists_isOpen_component (h : IsRegularZeroSet I k f) (x : M) :
    ∃ G, IsOpen G ∧ connectedComponentIn (zeroSet f) x = zeroSet f ∩ G := by
  have h1 : ∀ y ∈ connectedComponentIn (zeroSet f) x, ∃ G, IsOpen G ∧ y ∈ G ∧
      zeroSet f ∩ G ⊆ connectedComponentIn (zeroSet f) x := fun y hy => by
    obtain ⟨g, hg, hyg, G, hG, hGg⟩ := exists_patch h (connectedComponentIn_subset _ _ hy)
    refine ⟨G, hG, (hGg.subset hyg).2, ?_⟩
    rw [← hGg, connectedComponentIn_eq hy]
    exact (isPreconnected_range hg.continuous).subset_connectedComponentIn hyg
      (hGg.subset.trans inter_subset_left)
  choose! G hG hyG hGc using h1
  refine ⟨⋃ y ∈ connectedComponentIn (zeroSet f) x, G y, isOpen_biUnion hG,
    Subset.antisymm (fun y hy => ⟨connectedComponentIn_subset _ _ hy,
      mem_biUnion hy (hyG y hy)⟩) ?_⟩
  rintro y ⟨hy, hyU⟩
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hyU
  exact hGc z hz ⟨hy, hyz⟩

/-- In a component of a zero set of dimension one every point lies in an open arc. -/
theorem exists_arc_component (h : IsRegularZeroSet I k f) (hk : k = 1) {x : M}
    (y : connectedComponentIn (zeroSet f) x) :
    ∃ g : ℝ → connectedComponentIn (zeroSet f) x, IsOpenEmbedding g ∧ y ∈ range g := by
  subst hk
  obtain ⟨g, hg, hyg, G, hG, hGg⟩ := exists_patch h (connectedComponentIn_subset _ _ y.2)
  have hsub : range g ⊆ connectedComponentIn (zeroSet f) x := by
    rw [connectedComponentIn_eq y.2]
    exact (isPreconnected_range hg.continuous).subset_connectedComponentIn hyg
      (hGg.subset.trans inter_subset_left)
  let c : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.ofFinrankEq (by simp) : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1)).toHomeomorph
  have hsub' : ∀ t, g (c t) ∈ connectedComponentIn (zeroSet f) x := fun t => hsub (mem_range_self _)
  have hrange : range (g ∘ c) = range g := c.surjective.range_comp g
  refine ⟨fun t => ⟨g (c t), hsub' t⟩, ⟨(hg.comp c.isEmbedding).codRestrict _ hsub', ?_⟩, ?_⟩
  · refine isOpen_induced_iff.2 ⟨G, hG, Subset.antisymm (fun z hz => ?_) ?_⟩
    · obtain ⟨t, ht⟩ := hrange.symm.subset
        (hGg.symm.subset ⟨connectedComponentIn_subset _ _ z.2, hz⟩)
      exact ⟨t, Subtype.ext ht⟩
    · rintro _ ⟨t, rfl⟩
      exact (hGg.subset (mem_range_self _)).2
  · obtain ⟨t, ht⟩ := hrange.symm.subset hyg
    exact ⟨t, Subtype.ext ht⟩

end HandleCalculus.Gompf
