/-
The loop of a slab beside a graph of the core.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Straightened
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.SlabRingValue
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.System
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.PushImage

/-!
# The loop of a slab beside a graph of the core

The ring of radius `2` in the middle of a slab is the image of a ring of the tube, and in the
whole manifold it bounds the disc of the slab, which misses the core. So a graph of the core with
this ring has the class of the graph alone, times the dimension of the colour of the ring.

## Main results

* `LatticeConjectures.Skein.IsCellSystem.exists_pushGraph_eq`: graphs of the core in the manifold
  are pushed from space.
* `LatticeConjectures.Skein.IsCellSystem.exists_tubeRing`: the ring in the tube.
* `LatticeConjectures.Skein.IsCellSystem.mk_pushGraph_unionGraph_tubeRing`: its value.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB RibbonGraphB.Exists
open RibbonSkein
open scoped ContDiff Manifold Topology

universe w v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {D : Type*} [Finite D] [DecidableEq D] {V' E' F' P ι : Type*}
  {Γ : CombinatorialMapB D V' E' F'} {G : ThickGraph Γ}
  {tube : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ω : Set (ℝ × ℝ × ℝ)} {chart : ℝ × ℝ × ℝ → M}
  {slab : P → ℝ × ℝ × ℝ → M} {ball : ι → ℝ × ℝ × ℝ → M}

/-- **The ring in the tube**: a graph of space that is the ring of radius `2` in the tube. It
lies in the chart off the core, and the chart carries it onto the ring of the slab. -/
theorem IsCellSystem.exists_tubeRing
    (hs : IsCellSystem o G tube Ω chart slab ball)
    (htube : ∀ p, IsSpaceChart spaceManifoldOrientation (tube p)
      {q ∈ slabDom | 1 < planarNorm q}) (p : P) (X : C) :
    ∃ R : InManifold C spaceManifoldOrientation,
      R.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (tube p) (shapeFigure (slabRing X true 2 0)) ∧
      R.support ⊆ Ω \ G.core ∧
      (pushGraph (o' := o) chart R).figure =
        Figure.image I (slab p) (shapeFigure (slabRing X true 2 0)) := by
  have hN : shapePoints (slabRing X true 2 0) ⊆ {q ∈ slabDom | 1 < planarNorm q} := by
    rw [shapePoints_framedRing X true two_pos]
    rintro q ⟨hq, hw⟩
    exact ⟨⟨hq.trans_lt (by norm_num), hw ▸ by norm_num⟩, by rw [hq]; norm_num⟩
  obtain ⟨R, hR⟩ := exists_looseGraph (htube p) (isLoose_framedRing X true two_pos 0 0) hN
  have hU : tube p '' shapePoints (slabRing X true 2 0) ⊆ Ω :=
    image_subset_iff.2 fun q hq => (hs.slab_annulus p q (hN hq).1 (hN hq).2).1
  refine ⟨R, hR, fun x hx => ?_, ?_⟩
  · rw [support_of_figure_eq hR] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact ⟨hU (mem_image_of_mem _ hq), hs.tube_core p q (hN hq).1 (hN hq).2⟩
  · rw [hs.chart_isSpaceChart.isRegionEmbedding.figure_pushGraph (htube p) hN hU hR]
    refine image_eq_of_eventuallyEq fun q hq => ?_
    rw [← shapePoints_eq_figure] at hq
    have hopen := (htube p).isOpen.mem_nhds (hN hq)
    filter_upwards [hopen] with z hz
    exact (hs.slab_annulus p z hz.1 hz.2).2.symm

/-- A graph in the image of the core is pushed from a graph of the core. -/
theorem IsCellSystem.exists_pushGraph_eq [CompleteSpace E]
    (hs : IsCellSystem o G tube Ω chart slab ball)
    {T₀ : InManifold C o} (hT : T₀.support ⊆ chart '' G.core) :
    ∃ K₀ : InManifold C spaceManifoldOrientation,
      K₀.support ⊆ G.core ∧ pushGraph chart K₀ = T₀ := by
  obtain ⟨Q, hQ, hQΩ, hfig⟩ :=
    exists_shape_of_support_subset hs.chart_isSpaceChart (hT.trans (image_mono hs.core_subset))
  obtain ⟨K₀, hK⟩ := exists_looseGraph isSpaceChart_id hQ (subset_univ _)
  have hpts : shapePoints Q ⊆ G.core := fun q hq => by
    obtain ⟨z, hz, he⟩ := hT ((support_of_figure_eq hfig).symm ▸ mem_image_of_mem chart hq)
    exact hs.chart_isSpaceChart.injOn (hs.core_subset hz) (hQΩ hq) he ▸ hz
  refine ⟨K₀, by rw [support_of_figure_eq hK, image_id]; exact hpts, InManifold.ext_figure ?_⟩
  rw [hs.chart_isSpaceChart.isRegionEmbedding.figure_pushGraph isSpaceChart_id (subset_univ _)
    (by rwa [image_id]) hK, hfig]
  rfl

variable [T2Space M] [BraidedCategory C] {k : Type w} [CommRing k]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The ring of a slab beside a graph of the core** counts with the dimension of its colour in
the skein module of the manifold. -/
theorem IsCellSystem.mk_pushGraph_unionGraph_tubeRing
    (hs : IsCellSystem o G tube Ω chart slab ball) (hθ : TensorCat.IsRibbon θ) {p : P} {X : C}
    {e : k} (he : TensorCat.ribbonDim θ X = e • 𝟙 (𝟙_ C))
    {K R : InManifold C spaceManifoldOrientation} (hK : K.support ⊆ G.core)
    (hR : R.support ⊆ Ω \ G.core)
    (hfig : (pushGraph (o' := o) chart R).figure =
      Figure.image I (slab p) (shapeFigure (slabRing X true 2 0))) :
    skeinModule.mk k θ (pushGraph (o' := o) chart (unionGraph K R)) =
      e • skeinModule.mk k θ (pushGraph (o' := o) chart K) := by
  have hΦ := hs.chart_isSpaceChart.isRegionEmbedding
  have hKΩ := hK.trans hs.core_subset
  have hd : Disjoint K.support R.support :=
    disjoint_left.2 fun x hx hx' => (hR hx').2 (hK hx)
  refine (isRegionInvariant_mk (U := univ)).map_sup_framedRing hθ (hs.slab_family.isSpaceChart p)
    isOpen_univ (subset_univ _) two_pos (w := 0) (fun q hq hw => ?_) he true 0 ?_
  · have hdom : q ∈ slabDom := ⟨hq.trans_lt (by norm_num), hw ▸ by norm_num⟩
    refine ⟨hdom, mem_univ _, fun h => ?_⟩
    rw [hΦ.support_pushGraph hKΩ] at h
    exact disjoint_left.1 (hs.slab_disjoint_core p) (mem_image_of_mem _ hdom) (image_mono hK h)
  · have hRΩ := hR.trans sdiff_subset
    rw [hΦ.pushGraph_unionGraph hKΩ hRΩ hd, figure_unionGraph (?_), hfig]
    rw [hΦ.support_pushGraph hKΩ, hΦ.support_pushGraph hRΩ]
    exact disjoint_image_image fun x hx y hy e =>
      disjoint_left.1 hd hx (hΦ.injOn (hKΩ hx) (hRΩ hy) e ▸ hy)

end LatticeConjectures.Skein
