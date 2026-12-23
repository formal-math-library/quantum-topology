/-
Parts of an e-surface which are open and closed.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ImageMarking
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Surface.PreservesOrientation
import Canon.Surface.Curve
import Canon.Surface.PieceChart

/-!
# Open and closed parts of a surface

A subset `K` of an e-surface which is open and closed, for instance a component, is an e-surface.
Its boundary circles and the pieces into which curves cut it are those of the surface which lie in
`K`, and so are the charts of pieces.

## Main definitions

* `FurtherTheorems.MaximalMarkings.part X K hK`: the e-surface.

## Main results

* `FurtherTheorems.MaximalMarkings.image_connectedComponentIn`: components of subsets.
* `FurtherTheorems.MaximalMarkings.isPieceChart_val_comp_iff`: charts of pieces.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar TopologicalSpace

noncomputable section

namespace FurtherTheorems.MaximalMarkings

section Topology

variable {S : Type*} [TopologicalSpace S] {K : Opens S}

/-- A connected set meeting a subset which is open and closed lies in it. -/
theorem subset_of_isPreconnected (hK : IsClosed (K : Set S)) {A : Set S} (hA : IsPreconnected A)
    (h : (A ∩ K).Nonempty) : A ⊆ K :=
  hA.subset_isClopen ⟨hK, K.isOpen⟩ h

/-- The component of a point of an open and closed subset lies there. -/
theorem image_connectedComponentIn (hK : IsClosed (K : Set S)) {F : Set S} {x : K}
    (hx : (x : S) ∈ F) :
    connectedComponentIn F x = (↑) '' connectedComponentIn ((↑) ⁻¹' F : Set K) x := by
  have hC : connectedComponentIn F (x : S) ⊆ range ((↑) : K → S) := by
    rw [Subtype.range_coe]
    exact subset_of_isPreconnected hK isPreconnected_connectedComponentIn
      ⟨x, mem_connectedComponentIn hx, x.2⟩
  refine subset_antisymm ?_ ((isPreconnected_connectedComponentIn.image _
    continuous_subtype_val.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hx))
      (image_subset_iff.2 (connectedComponentIn_subset _ _)))
  rw [← image_preimage_eq_of_subset hC]
  refine image_mono (IsPreconnected.subset_connectedComponentIn ?_ (mem_connectedComponentIn hx)
    (preimage_mono (connectedComponentIn_subset _ _)))
  rw [← (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding ((↑) : K → S)).isInducing
    |>.isPreconnected_image, image_preimage_eq_of_subset hC]
  exact isPreconnected_connectedComponentIn

end Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {K : Opens S} (hK : IsClosed (K : Set S))

/-- A subset of an e-surface which is open and closed is an e-surface. -/
def part (X : ESurface I S) (K : Opens S) (hK : IsClosed (K : Set S)) : ESurface I K where
  orientation := X.orientation.restrictOpens K
  finrank_eq_two := X.finrank_eq_two
  t2Space := have := X.t2Space; inferInstance
  compactSpace := have := X.compactSpace; isCompact_iff_compactSpace.1 hK.isCompact
  markedPoints := (↑) ⁻¹' X.markedPoints
  markedPoints_subset := by
    rw [ModelWithCorners.boundary_open]
    exact preimage_mono X.markedPoints_subset
  existsUnique_markedPoint := fun x hx => by
    rw [ModelWithCorners.boundary_open] at hx ⊢
    obtain ⟨p, ⟨hp, hpx⟩, hu⟩ := X.existsUnique_markedPoint x hx
    have he := image_connectedComponentIn (F := I.boundary S) hK hx
    rw [he] at hpx
    obtain ⟨q, hq, rfl⟩ := hpx
    exact ⟨q, ⟨hp, hq⟩, fun r hr => Subtype.ext (hu r ⟨hr.1, he ▸ mem_image_of_mem _ hr.2⟩)⟩

variable {X : ESurface I S} {D : Set (Set K)} {D' : Set (Set S)} {V : Set K} {V' : Set S}

omit [IsManifold I ∞ S] in
include hK in
/-- The boundary circles of the part are those of the surface in it. -/
theorem isBoundaryCircle_image_iff {d : Set K} :
    IsBoundaryCircle I ((↑) '' d : Set S) ↔ IsBoundaryCircle I d := by
  have hb : I.boundary K = (↑) ⁻¹' I.boundary S := ModelWithCorners.boundary_open
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, -, rfl⟩ : x ∈ ((↑) '' d : Set S) := h ▸ mem_connectedComponentIn hx
    refine ⟨y, hb ▸ hx, ?_⟩
    rw [image_connectedComponentIn hK hx, Subtype.val_injective.image_injective.eq_iff] at h
    rw [h, hb]
  · rintro ⟨x, hx, rfl⟩
    rw [hb] at hx ⊢
    exact ⟨x, hx, (image_connectedComponentIn (F := I.boundary S) hK hx).symm⟩

omit [IsManifold I ∞ S] in
/-- The curves in the part cut it as all curves cut the surface. -/
theorem preimage_region (hD : ((↑) ⁻¹' ⋃₀ D' : Set K) = ⋃₀ D) :
    ((↑) ⁻¹' (I.boundary S ∪ ⋃₀ D')ᶜ : Set K) = (I.boundary K ∪ ⋃₀ D)ᶜ := by
  rw [preimage_compl, preimage_union, hD, ModelWithCorners.boundary_open]

omit [IsManifold I ∞ S] in
include hK in
/-- The pieces of the part are those of the surface in it. -/
theorem isCutComponent_image_iff (hD : ((↑) ⁻¹' ⋃₀ D' : Set K) = ⋃₀ D) {U : Set K} :
    IsCutComponent I D' ((↑) '' U) ↔ IsCutComponent I D U := by
  have hr := preimage_region (I := I) hD
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, -, rfl⟩ : x ∈ ((↑) '' U : Set S) := h ▸ mem_connectedComponentIn hx
    refine ⟨y, hr ▸ hx, ?_⟩
    rw [image_connectedComponentIn hK hx, Subtype.val_injective.image_injective.eq_iff] at h
    rw [h, hr]
  · rintro ⟨x, hx, rfl⟩
    rw [← hr] at hx ⊢
    exact ⟨x, hx, (image_connectedComponentIn (F := (I.boundary S ∪ ⋃₀ D')ᶜ) hK hx).symm⟩

/-- **Charts of pieces of the part.**  A chart of a piece of the part is one of the surface. -/
theorem isPieceChart_val_comp_iff (hD : ((↑) ⁻¹' ⋃₀ D' : Set K) = ⋃₀ D)
    (hD' : (fun c : Set K => ((↑) '' c : Set S)) ⁻¹' D' = D) (hV : ((↑) ⁻¹' V' : Set K) = V)
    {R : ℝ} {a : Finset ℂ} {φ : ℂ → K} :
    IsPieceChart X D' V' R a ((↑) ∘ φ) ↔ IsPieceChart (part X K hK) D V R a φ := by
  have hinj : ∀ {T : Set ℂ}, InjOn (((↑) : K → S) ∘ φ) T ↔ InjOn φ T := fun {T} =>
    ⟨fun h => InjOn.of_comp h, fun h => Subtype.val_injective.comp_injOn h⟩
  refine and_congr Topology.IsInducing.subtypeVal.continuousOn_iff.symm (and_congr hinj
    (and_congr ?_ (and_congr Iff.rfl (and_congr (forall₂_congr fun C _ => and_congr hinj ?_) ?_))))
  · rw [image_comp, isCutComponent_image_iff hK hD]
  · rw [image_comp, isBoundaryCircle_image_iff hK, ← hD']
    rfl
  · rw [← hV]
    rfl

/-- A map onto a piece in an open and closed subset of the surface, read as a map to this
subset. -/
theorem exists_eqOn_val_comp {φ : ℂ → S} {T : Set ℂ} (hne : T.Nonempty) (hφ : MapsTo φ T K) :
    ∃ ψ : ℂ → K, EqOn ((↑) ∘ ψ) φ T := by
  classical
  obtain ⟨z₀, hz₀⟩ := hne
  refine ⟨fun z => if h : φ z ∈ K then ⟨φ z, h⟩ else ⟨φ z₀, hφ hz₀⟩, fun z hz => ?_⟩
  rw [Function.comp_apply, dif_pos (show φ z ∈ K from hφ hz)]

end FurtherTheorems.MaximalMarkings
