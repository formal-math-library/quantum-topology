/-
Curve diagrams of a ring of the plane, on a surface.
-/
import Canon.Lemmas.FurtherNotions.Bracelet.JordanClass
import Canon.Lemmas.MarkedSurface.CircleDiagram

/-!
# Diagrams in an annular neighbourhood

A curve diagram of the ring `1 < ‖z‖ < 3` of the plane, the points off the ring being marked, gives
a curve diagram of every surface with an annular neighbourhood parametrised by the ring, and the two
resolutions of a crossing in the ring are the two resolutions on the surface.

* `FurtherNotions.Bracelet.isCurveDiagram_ringMap`: diagrams of the ring are diagrams of the surface.
* `FurtherNotions.Bracelet.isResolution_ringMap`: resolutions in the ring are resolutions on the
  surface.
* `FurtherNotions.Bracelet.mk_ringMap_eq_add`: the class of a diagram of the ring is the sum of the
  classes of its resolutions.
* `FurtherNotions.Bracelet.mk_ringMap_union`: the class of a disjoint union is the product.
-/

open Set Topology MarkedSurface

namespace FurtherNotions.Bracelet

variable {S : Type*} [TopologicalSpace S] {M L : Set S} {c : Circle × ℝ → S} {K K₁ K₂ : Set ℂ}
  {p : ℂ}

/-- A curve diagram of the ring is a curve diagram of the surface. -/
theorem isCurveDiagram_ringMap (hc : IsAnnularNeighbourhood M L c) (hKr : K ⊆ ring)
    (hK : IsCurveDiagram ringᶜ K) : IsCurveDiagram M (ringMap c '' K) where
  isCompact := hK.isCompact.image_of_continuousOn ((continuousOn_ringMap hc).mono hKr)
  unmarked := by
    rintro _ ⟨z, hz, rfl⟩ -
    exact (hK.unmarked z hz fun h => h (hKr hz)).imp
      (planarAt_ringMap_image hc hKr (hKr hz)) (planarAt_ringMap_image hc hKr (hKr hz))
  marked := by
    rintro _ ⟨z, hz, rfl⟩ h
    exact (ringMap_notMem hc (hKr hz) h).elim
  finite_marked := by
    have h : ringMap c '' K ∩ M = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨w, hw, rfl⟩, hM⟩
      exact ringMap_notMem hc (hKr hw) hM
    rw [h]
    exact finite_empty

/-- The resolutions of a diagram of the ring are its resolutions on the surface. -/
theorem isResolution_ringMap (hc : IsAnnularNeighbourhood M L c) (hKr : K ⊆ ring)
    (hK₁ : K₁ ⊆ ring) (hK₂ : K₂ ⊆ ring) (h : IsResolution ringᶜ K p K₁ K₂) :
    IsResolution M (ringMap c '' K) (ringMap c p) (ringMap c '' K₁) (ringMap c '' K₂) := by
  obtain ⟨r, hrs, hrt, hr⟩ := exists_ringChart hc
  obtain ⟨e, hp, h0, hQ, hM, hKe, hK₁e, hK₂e, ho₁, ho₂⟩ := h
  have hleft : ∀ w ∈ ring, r (ringMap c w) = w := fun w hw => by
    rw [← hr w hw]
    exact r.right_inv (hrt ▸ hw)
  have hmem : ∀ w ∈ ring, ringMap c w ∈ r.source := fun w hw => by
    rw [← hr w hw]
    exact r.map_target (hrt ▸ hw)
  have hring : ∀ w ∈ e.source, |(e w).re| + |(e w).im| ≤ 1 → w ∈ ring := fun w hw h1 => by
    by_contra h2
    exact (hM w ⟨hw, h2⟩).not_ge h1
  have hpr : p ∈ ring := hring p hp (by rw [h0]; norm_num)
  -- the image of a subset of the ring, in the composite chart
  have himg : ∀ {X : Set ℂ} {A : Set ℂ}, X ⊆ ring → e '' (X ∩ e.source) = A ∩ e.target →
      (r.trans e) '' (ringMap c '' X ∩ (r.trans e).source) = A ∩ (r.trans e).target := by
    intro X A hX hXe
    rw [image_inter_source_eq_iff] at hXe ⊢
    intro x hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    have h1 : ringMap c (r x) = x := by
      rw [← hr _ (hrt ▸ r.map_source hx.1), r.left_inv hx.1]
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← hXe _ hx.2]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rwa [hleft w (hX hw)]
    · exact fun h => ⟨r x, h, h1⟩
  have hout : ∀ {X : Set ℂ}, X ⊆ ring → X \ e.source = K \ e.source →
      ringMap c '' X \ (r.trans e).source = ringMap c '' K \ (r.trans e).source := by
    intro X hX hXK
    have hs : ∀ {Y Z : Set ℂ}, Y ⊆ ring → Y \ e.source ⊆ Z →
        ringMap c '' Y \ (r.trans e).source ⊆ ringMap c '' Z \ (r.trans e).source := by
      rintro Y Z hY hYZ _ ⟨⟨w, hw, rfl⟩, hws⟩
      refine ⟨mem_image_of_mem _ (hYZ ⟨hw, fun h => hws ?_⟩), hws⟩
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hmem w (hY hw), by rwa [mem_preimage, hleft w (hY hw)]⟩
    exact Subset.antisymm (hs hX (hXK.subset.trans sdiff_subset))
      (hs hKr (hXK.superset.trans sdiff_subset))
  refine ⟨r.trans e, ?_, ?_, fun w hw => ?_, ?_, himg hKr hKe, himg hK₁ hK₁e, himg hK₂ hK₂e,
    hout hK₁ ho₁, hout hK₂ ho₂⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hmem p hpr, by rwa [mem_preimage, hleft p hpr]⟩
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hleft p hpr, h0]
  · rw [OpenPartialHomeomorph.trans_target]
    refine ⟨hQ hw, ?_⟩
    rw [mem_preimage, hrt]
    exact hring _ (e.map_target (hQ hw)) (by rwa [e.right_inv (hQ hw)])
  · rintro x ⟨hx, hxM⟩
    rw [OpenPartialHomeomorph.trans_source] at hx
    have h1 : r x ∈ ring := hrt ▸ r.map_source hx.1
    exact (ringMap_notMem hc h1 (by rwa [← hr _ h1, r.left_inv hx.1])).elim

/-- The class of a diagram of the ring is the sum of the classes of its two resolutions. -/
theorem mk_ringMap_eq_add [T2Space S] (hc : IsAnnularNeighbourhood M L c) (hKr : K ⊆ ring)
    (hK₁ : K₁ ⊆ ring) (hK₂ : K₂ ⊆ ring) (hK : IsCurveDiagram ringᶜ K)
    (h : IsResolution ringᶜ K p K₁ K₂) :
    SkeinAlgebra.mk M (ringMap c '' K) =
      SkeinAlgebra.mk M (ringMap c '' K₁) + SkeinAlgebra.mk M (ringMap c '' K₂) :=
  SkeinAlgebra.mk_eq_add_of_isResolution_of_t2 (isCurveDiagram_ringMap hc hKr hK)
    (isResolution_ringMap hc hKr hK₁ hK₂ h)

/-- The class of the union of two disjoint diagrams of the ring is the product of the classes. -/
theorem mk_ringMap_union (hc : IsAnnularNeighbourhood M L c) (hK₁r : K₁ ⊆ ring) (hK₂r : K₂ ⊆ ring)
    (hK₁ : IsCurveDiagram ringᶜ K₁) (hK₂ : IsCurveDiagram ringᶜ K₂)
    (hu : IsCurveDiagram ringᶜ (K₁ ∪ K₂)) (hd : Disjoint K₁ K₂) :
    SkeinAlgebra.mk M (ringMap c '' (K₁ ∪ K₂)) =
      SkeinAlgebra.mk M (ringMap c '' K₁) * SkeinAlgebra.mk M (ringMap c '' K₂) := by
  have hd' : ∀ q, q ∉ ringMap c '' K₁ ∩ ringMap c '' K₂ := by
    rintro _ ⟨⟨z, hz, rfl⟩, w, hw, h⟩
    obtain rfl := injOn_ringMap hc (hK₂r hw) (hK₁r hz) h
    exact disjoint_left.1 hd hz hw
  have h := isCurveDiagram_ringMap hc (union_subset hK₁r hK₂r) hu
  rw [image_union] at h ⊢
  exact SkeinAlgebra.mk_union_of_transverse (isCurveDiagram_ringMap hc hK₁r hK₁)
    (isCurveDiagram_ringMap hc hK₂r hK₂) h
    ⟨fun q hq => (hd' q hq).elim, fun q hq => (hd' q hq).elim⟩

end FurtherNotions.Bracelet
