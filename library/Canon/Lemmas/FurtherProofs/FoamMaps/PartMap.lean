/-
Parts of bifolds as parts of their orbifolds.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.Composite

/-!
# Parts of bifolds

A part of a bifold is open in it, with its own topology, and its changes of charts are changes of
charts of the bifold.

## Main definition

* `FurtherProofs.FoamMaps.IsPart.map`: the part as a part of the orbifold.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb
open FurtherProofs.Orbifold.Official (Bifold nhds_chart)

noncomputable section

namespace FurtherProofs.FoamMaps.IsPart

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] {S : Set W} {A : BifoldAtlas n I W S} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W'] {S' : Set W'}
  {A' : BifoldAtlas n I' W' S'} {j : W' → W} {k : A'.Index → A.Index} (h : IsPart A' A j k)
include h

/-- The part is open, with its own topology. -/
theorem isOpenEmbedding : Topology.IsOpenEmbedding j := by
  have h1 (p : W') : 𝓝 (j p) = map j (𝓝 p) := by
    obtain ⟨i, x, hx, rfl⟩ := A'.exists_chart p
    rw [← h.chart_eq i hx, nhds_chart A (k i) (h.domain_eq i ▸ hx), nhds_chart A' i hx, map_map]
    refine map_congr ?_
    filter_upwards [(A'.isOpen_domain i).mem_nhds hx] with y hy using h.chart_eq i hy
  exact .of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.2 fun p => (h1 p).ge) h.injective (.of_nhds_le fun p => (h1 p).le)

/-- The changes of charts of the part. -/
theorem isLift {i l : A'.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (hψ : A'.IsLift i l U ψ) : A.IsLift (k i) (k l) U ψ := by
  refine ⟨hψ.1, h.domain_eq i ▸ hψ.2.1, h.domain_eq l ▸ hψ.2.2.1, hψ.2.2.2.1, fun x hx => ?_⟩
  rw [h.chart_eq l (hψ.2.2.1 hx), h.chart_eq i (hψ.2.1 hx), hψ.2.2.2.2 x hx]

theorem isRegularPoint_iff {i : A'.Index} {x : Coord n} :
    A.IsRegularPoint (k i) x ↔ A'.IsRegularPoint i x := by
  rw [BifoldAtlas.IsRegularPoint, BifoldAtlas.IsRegularPoint, h.domain_eq, h.axes_eq]

/-- The singular set of the part. -/
theorem preimage_eq : j ⁻¹' S = S' := by
  ext m
  obtain ⟨i, x, hx, rfl⟩ := A'.exists_chart m
  rw [mem_preimage, ← h.chart_eq i hx, A.chart_mem_iff _ x (h.domain_eq i ▸ hx), h.axes_eq,
    A'.chart_mem_iff i x hx]

variable [Nonempty W']

/-- The part as a part of the orbifold. -/
def map : OpenPartialHomeomorph (Bifold A') (Bifold A) :=
  h.isOpenEmbedding.toOpenPartialHomeomorph (X := W') (Y := W)

theorem coe_map : (h.map : W' → W) = j := rfl

theorem source_map : h.map.source = univ := rfl

theorem target_map : (h.map.target : Set W) = range j := image_univ

end FurtherProofs.FoamMaps.IsPart
