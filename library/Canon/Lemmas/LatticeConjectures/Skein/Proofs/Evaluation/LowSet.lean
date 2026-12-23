/-
The neighbourhood of the surface into which a drawing is compressed, and the layer of the probe.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.BoxLines
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.Compression

/-!
# The neighbourhood of the surface below the probe

The compression of a drawing ends in the set of the points that are near the surface in every
chart of a vertex and near the middle lines in the middles of the bands. The states stay in it
during the compression, and the probe and all points of the middle parts away from the middle
lines lie outside it.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.lowSet`: the points near the surface.
* `LatticeConjectures.Skein.ThickGraph.IsLayerPoint`: the points of a middle layer.

## Main results

* `LatticeConjectures.Skein.ThickGraph.mapsTo_compress_lowSet`: the compression ends there.
* `LatticeConjectures.Skein.ThickGraph.compress_stateShape_mem`: states stay there.
* `LatticeConjectures.Skein.ThickGraph.notMem_lowSet_of_isLayerPoint`: middle layers do not meet it.
* `LatticeConjectures.Skein.ThickGraph.disjoint_lowSet_probeGraph`: the probe does not meet it.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB
open scoped ContDiff Topology Manifold

noncomputable section

universe u v w

namespace LatticeConjectures.Skein

namespace ThickGraph

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ)

/-- The points of the region of height less than `ε` in the charts of the vertices and closer
than `ε` to the middle lines in the middles of the bands. -/
def lowSet (ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {y | y ∈ G.region ∧ (∀ v p, p ∈ vertexDom → y = G.vertexMap v p → |p.2.2| < ε) ∧
    ∀ e q, q ∈ bandDom → q.1 ∈ Icc (1 / 4 : ℝ) (3 / 4) → y = G.bandMap e q →
      |q.2.1| < ε ∧ |q.2.2| < ε}

/-- A point at height `z` over the surface, on the middle line where it lies in a band. -/
def IsLayerPoint (z : ℝ) (y : ℝ × ℝ × ℝ) : Prop :=
  (∃ v p, p ∈ vertexDom ∧ p.2.2 = z ∧ y = G.vertexMap v p) ∨
    ∃ e q, q ∈ bandDom ∧ q.2 = (0, z) ∧ y = G.bandMap e q

variable {G}

/-- At the time `1` the compression maps the region into the neighbourhood. -/
theorem mapsTo_compress_lowSet (hΓ : Γ.IsTrivalent) {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1 / 4) :
    MapsTo (G.compress ε 1) G.region (G.lowSet ε) := fun _ hy =>
  ⟨G.core_subset_region (G.mapsTo_compress_one hΓ h₀ hε hy),
    fun _ _ hp h => G.abs_height_lt_of_compress_one h₀ (hε.trans (by norm_num)) hy hp h,
    fun _ _ hq hq₁ h => G.abs_lt_of_compress_one h₀ (hε.trans (by norm_num)) hy hq hq₁ h⟩

/-- A layer point has its height in every chart. -/
theorem IsLayerPoint.coords {z : ℝ} {y : ℝ × ℝ × ℝ} (h : G.IsLayerPoint z y) :
    (∀ v p, p ∈ vertexDom → y = G.vertexMap v p → p.2.2 = z) ∧
      ∀ e q, q ∈ bandDom → q.1 ∈ Icc (1 / 4 : ℝ) (3 / 4) → y = G.bandMap e q → q.2 = (0, z) := by
  have hov : ∀ {e q v p}, q ∈ bandDom → p ∈ vertexDom → G.bandMap e q = G.vertexMap v p →
      (q.1 < 1 / 4 ∨ 3 / 4 < q.1) ∧ p.2.2 = q.2.2 := fun {e q v p} hq hp he => by
    rcases G.overlap e q hq v p hp he with ⟨ht, -⟩ | ⟨ht, -⟩
    · rw [G.bandMap_start e q hq ht] at he
      exact ⟨Or.inl ht, by rw [← (G.vertexMap_inj (G.start_mem_vertexDom hq ht _) hp he).2]⟩
    · rw [G.bandMap_end e q hq ht] at he
      exact ⟨Or.inr ht, by rw [← (G.vertexMap_inj (G.end_mem_vertexDom hq ht _) hp he).2]⟩
  rcases h with ⟨v, p, hp, hz, rfl⟩ | ⟨e, q, hq, hz, rfl⟩
  · refine ⟨fun w p' hp' he => by rw [← (G.vertexMap_inj hp hp' he).2, hz],
      fun e q hq hq₁ he => ?_⟩
    rcases (hov hq hp he.symm).1 with h | h <;> linarith [hq₁.1, hq₁.2]
  · refine ⟨fun v p hp he => by rw [(hov hq hp he).2, hz], fun e' q' hq' hq₁ he => ?_⟩
    obtain rfl : e = e' := by
      by_contra hne
      exact Set.disjoint_left.1 (G.bandMap_disjoint hne) (mem_image_of_mem _ hq)
        (he ▸ mem_image_of_mem _ hq')
    rw [← (G.bandMap_positive e).injOn hq hq' he, hz]

/-- The layer of height zero lies in every such neighbourhood. -/
theorem mem_lowSet_of_isLayerPoint {ε : ℝ} (h₀ : 0 < ε) {y : ℝ × ℝ × ℝ}
    (h : G.IsLayerPoint 0 y) : y ∈ G.lowSet ε := by
  obtain ⟨h1, h2⟩ := h.coords
  refine ⟨?_, fun v p hp he => by simp [h1 v p hp he, h₀],
    fun e q hq hq₁ he => by simp [h2 e q hq hq₁ he, h₀]⟩
  rcases h with ⟨v, p, hp, -, rfl⟩ | ⟨e, q, hq, -, rfl⟩
  exacts [G.vertexMap_mem_region hp, G.bandMap_mem_region hq]

/-- A layer of greater height does not meet the neighbourhood. -/
theorem notMem_lowSet_of_isLayerPoint {ε z : ℝ} (hz : ε ≤ |z|) {y : ℝ × ℝ × ℝ}
    (h : G.IsLayerPoint z y) : y ∉ G.lowSet ε := by
  rintro ⟨-, hv, he⟩
  rcases h with ⟨v, p, hp, rfl, hy⟩ | ⟨e, q, hq, hq₂, hy⟩
  · exact (hv v p hp hy).not_ge hz
  · have hq' : q.2.2 = z := by rw [hq₂]
    subst hq'
    rcases lt_or_ge q.1 (1 / 4) with ht | ht
    · exact (hv _ _ (G.start_mem_vertexDom hq ht _)
        (hy.trans (G.bandMap_start e q hq ht))).not_ge hz
    rcases le_or_gt q.1 (3 / 4) with ht' | ht'
    · exact (he e q hq ⟨ht, ht'⟩ hy).2.not_ge hz
    · exact (hv _ _ (G.end_mem_vertexDom hq ht' _)
        (hy.trans (G.bandMap_end e q hq ht'))).not_ge hz

/-- The compression keeps the layer of height zero. -/
theorem IsLayerPoint.compress {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) (t : ℝ) {y : ℝ × ℝ × ℝ}
    (h : G.IsLayerPoint 0 y) : G.IsLayerPoint 0 (G.compress ε t y) := by
  rcases h with ⟨v, p, hp, hz, rfl⟩ | ⟨e, q, hq, hz, rfl⟩
  · exact Or.inl ⟨v, _, vertexShrink_mem_vertexDom h₀ hε hp t,
      by simp [vertexShrink, hz], G.compress_vertexMap h₀ hε t v hp⟩
  · exact Or.inr ⟨e, _, bandShrink_mem_bandDom h₀ hε hq t,
      by simp [bandShrink, hz], G.compress_bandMap ε t e hq⟩

/-- A point of a star on the line of a layer is a point of that layer. -/
theorem isLayerPoint_starMap (hΓ : Γ.IsTrivalent) (d : D) {y z : ℝ}
    (h : ((legPosition Γ G.base d, y, z) : ℝ × ℝ × ℝ) ∈ starDom) :
    G.IsLayerPoint z (G.starMap (Γ.vert d) (legPosition Γ G.base d, y, z)) := by
  rcases starDom_cases (G := G) hΓ (Γ.vert d) h with hv | hc
  · exact Or.inl ⟨_, _, hv, rfl, starMap_of_mem hv⟩
  · obtain ⟨hx, hy, hz⟩ := hc
    have hc' : ((legPosition Γ G.base d, y, z) : ℝ × ℝ × ℝ) ∈
        starColumn (legPosition Γ G.base d) := ⟨⟨by linarith, by linarith⟩, hy, hz⟩
    refine Or.inr ⟨_, _, (legBand_mem (head := G.isHead d) hc').1, ?_,
      (starMap_eventuallyEq hΓ d hc').self_of_nhds⟩
    cases G.isHead d <;> simp [legBand]

variable [Fintype D] [Fintype V] [Fintype E] {C : Type w} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

omit [Fintype D] in
/-- The points of a state lie in the layer of height zero. -/
theorem isLayerPoint_stateShape {hΓ : Γ.IsTrivalent} {up : E → Bool} {col : E → C}
    {φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v} {y : ℝ × ℝ × ℝ}
    (hy : y ∈ shapePoints (G.stateShape hΓ up col φ)) : G.IsLayerPoint 0 y := by
  rcases hy with hy | hy <;> simp only [mem_iUnion, mem_image] at hy
  · obtain ⟨r, s, hs, rfl⟩ := hy
    obtain ⟨h0, h1⟩ := edgeParam_mem s
    refine (?_ : G.IsLayerPoint 0 (G.corePoint ((Fintype.equivFin E).symm r) (edgeParam s)))
    rcases G.corePoint_cases ((Fintype.equivFin E).symm r) (edgeParam s) with
      ⟨ht, he⟩ | ⟨ht, he⟩ | ⟨ht, he⟩ <;> rw [he]
    · exact Or.inl ⟨_, _, G.legLine_mem_vertexDom ⟨by linarith, by linarith⟩, rfl, rfl⟩
    · exact Or.inr ⟨_, _, midLine_mem_bandDom ht, rfl, rfl⟩
    · exact Or.inl ⟨_, _, G.legLine_mem_vertexDom ⟨by linarith, by linarith⟩, rfl, rfl⟩
  · obtain ⟨c, q, -, rfl⟩ := hy
    exact Or.inl ⟨_, _, couponSquare_mem q, rfl, rfl⟩

omit [Fintype D] in
/-- States stay in the neighbourhood during the compression. -/
theorem compress_stateShape_mem {hΓ : Γ.IsTrivalent} {up : E → Bool} {col : E → C}
    {φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v} {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) (t : ℝ)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ shapePoints (G.stateShape hΓ up col φ)) :
    G.compress ε t y ∈ G.lowSet ε :=
  mem_lowSet_of_isLayerPoint h₀ ((isLayerPoint_stateShape hy).compress h₀ hε t)

/-- The points of the probe lie in the layer of height `3 / 4`. -/
theorem isLayerPoint_probeGraph {hΓ : Γ.IsTrivalent} {up : E → Bool} {col : E → C}
    {ψ : ∀ v, G.coupColour up col v ⟶ 𝟙_ C} {y : ℝ × ℝ × ℝ}
    (hy : y ∈ (G.probeGraph up hΓ col ψ).support) : G.IsLayerPoint (3 / 4) y := by
  have h34 : layerHeight true = 3 / 4 := if_pos rfl
  have hfig := figure_probeGraph G up hΓ col ψ
  rw [InManifold.support_eq_figure,
    show (G.probeGraph up hΓ col ψ).strands = _ from congrArg Prod.fst hfig,
    show (G.probeGraph up hΓ col ψ).coupons = _ from congrArg Prod.snd hfig] at hy
  simp only [Figure.image, layerFigure, midFigure, curveFigure, curveFigureOn, Prod.fst_sup,
    Prod.snd_sup, Prod.fst_iSup, Prod.snd_iSup, sup_eq_union, iSup_eq_iUnion, iUnion_empty,
    union_empty, empty_union, mem_union, mem_image, mem_iUnion, mem_ofPred_eq] at hy
  rcases hy with ⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨w, ⟨w₀, hw₀, -, hsame⟩, hy⟩
  · rcases hz with ⟨d, s, -, a, -, b, -, c, rfl⟩ | ⟨e, T, hT, a, -, b, -, c, rfl⟩
    · simpa [halfStrand, h34] using isLayerPoint_starMap (G := G) hΓ d
        (halfLine_mem (legPosition_places (G := G) d) true s)
    · exact Or.inr ⟨e, _, ⟨⟨by linarith [hT.1], by linarith [hT.2]⟩, by norm_num,
          by norm_num [h34]⟩,
        by simp [h34], rfl⟩
  · obtain ⟨v, rfl⟩ := hw₀
    rw [hsame.range_eq] at hy
    obtain ⟨q, rfl⟩ := hy
    exact Or.inl ⟨v, _, (layerSquare_mem true q.1).1, by simp [layerSquare, h34], rfl⟩

/-- The probe lies outside the neighbourhood. -/
theorem disjoint_lowSet_probeGraph {hΓ : Γ.IsTrivalent} {up : E → Bool} {col : E → C}
    {ψ : ∀ v, G.coupColour up col v ⟶ 𝟙_ C} {ε : ℝ} (hε : ε ≤ 3 / 4) :
    Disjoint (G.lowSet ε) (G.probeGraph up hΓ col ψ).support :=
  disjoint_left.2 fun _ hy hp => notMem_lowSet_of_isLayerPoint
    (hε.trans (by norm_num)) (isLayerPoint_probeGraph hp) hy

end ThickGraph

end LatticeConjectures.Skein
