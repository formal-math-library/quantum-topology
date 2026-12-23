import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.MarkedSurface.CurveDiagram

/-!
# The covering of an annulus by a strip

Let `c` be a map of `Circle × ℝ` to a space `S` that embeds the closed annulus `Circle × [-1, 1]`
and maps the open annulus `Circle × (-1, 1)` onto an open set.  The strip `|im w| < 1` of the
plane covers the open annulus in `S` by `w ↦ c (exp (2 π i re w), im w)`, and this covering is a
local homeomorphism.  So the local shape of a subset of the annulus can be read in the strip.

* `MarkedSurface.annulusCover c`: the covering map.
* `FurtherProofs.DInvariant.MarkedSurface.PlanarAt.map_openPartialHomeomorph`: local shapes are
  carried along partial homeomorphisms. -/

open Set Topology

open scoped Real

namespace FurtherProofs.DInvariant.MarkedSurface

open _root_.MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- Local shapes are carried along partial homeomorphisms: if membership in `K` of the image of
a point of the source of `F` is membership of that point in `K'`, then `K` has at `F x` the local
shape of `K'` at `x`. -/
theorem PlanarAt.map_openPartialHomeomorph {T : Type*} [TopologicalSpace T]
    (F : OpenPartialHomeomorph T S) {K' : Set T} {K : Set S} {x : T} {A : Set ℂ}
    (hx : x ∈ F.source) (hK : ∀ y ∈ F.source, F y ∈ K ↔ y ∈ K') (h : PlanarAt K' x A) :
    PlanarAt K (F x) A := by
  obtain ⟨e, hxe, he0, hKe⟩ := h
  rw [image_inter_source_eq_iff] at hKe
  refine ⟨F.symm.trans e, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨F.map_source hx, ?_⟩
    change F.symm (F x) ∈ e.source
    rwa [F.left_inv hx]
  · change e (F.symm (F x)) = 0
    rwa [F.left_inv hx]
  · rw [image_inter_source_eq_iff]
    intro p hp
    rw [OpenPartialHomeomorph.trans_source] at hp
    obtain ⟨hp1, hp2⟩ := hp
    have h1 : F (F.symm p) = p := F.right_inv hp1
    have h2 := hK (F.symm p) (F.map_target hp1)
    rw [h1] at h2
    rw [h2]
    exact hKe (F.symm p) hp2

end FurtherProofs.DInvariant.MarkedSurface
