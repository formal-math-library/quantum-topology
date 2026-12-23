/-
Cappings of one balanced diagram with a common split stabilisation.
-/
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.CappedStabilisation
import Canon.Lemmas.FloerApplications.Based.Stab.Proofs.SplitPartners

/-!
# A split stabilisation serves all cappings around its core

A split stabilisation of one capped diagram is, read through the part inside, a split
stabilisation of every other capping of the same balanced diagram around a compact set that holds
all points that are not outer.  So all these cappings have the same hat groups.

## Main results

* `FarFloer.Sutured.isSplitStabilisation_of_core`: the stabilisation read on another capping.
* `FarFloer.Sutured.exists_core_hasSameHatGroups_of_isSplitStabilisation`: cappings around the
  core of a split stabilisation have the same hat groups.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured
open Manifold3 (circleSet)

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}

open Based in
/-- **A split stabilisation read on another capping.**  A split stabilisation of a capped diagram
is one of every capping of the same diagram, when a compact set with the circles in its interior
and all other points outer lies in both open pieces and goes into the domain. -/
theorem isSplitStabilisation_of_core {K₁ K₂ : Set D.Surface} (C₀ : D.Capping K₁)
    (C : D.Capping K₂) (hs : 0 < D.size) {B' : BasedDiagram}
    {f : OpenPartialHomeomorph C₀.Closed B'.Surface} {W : Set B'.Surface}
    {σ τ : Option (Fin D.size) ≃ Fin B'.d} {c : B'.Surface} {K' : Set C₀.Closed}
    (h : Based.IsSplitStabilisation (cappedDiagram C₀ hs) B' f W σ τ c K') {K : Set D.Surface}
    (hK : IsCompact K) (hK₀ : K ⊆ C₀.map.source) (hKC : K ⊆ C.map.source)
    (hKf : C₀.map '' K ⊆ f.source)
    (hint : circleSet D.lower ∪ circleSet D.upper ⊆ interior K)
    (hout : Kᶜ ⊆ D.outerRegions) :
    Based.IsSplitStabilisation (cappedDiagram C hs) B' ((C.map.symm.trans C₀.map).trans f) W σ τ c
      (C.map '' K) := by
  set g := (C.map.symm.trans C₀.map).trans f
  have hbase₀ : ∀ {q}, q ∈ C₀.map.source → _ := fun {q} hq =>
    map_mem_baseRegion_iff C₀ hs hK hK₀ hout (p := q) hq
  have hbase : ∀ {q}, q ∈ C.map.source → _ := fun {q} hq =>
    map_mem_baseRegion_iff C hs hK hKC hout (p := q) hq
  have hsrc : ∀ {p}, p ∈ g.source →
      p ∈ C.map.target ∧ C.map.symm p ∈ C₀.map.source ∧ C₀.map (C.map.symm p) ∈ f.source :=
    fun {p} hp => by simpa [g, and_assoc] using hp
  have hmem : ∀ {q}, q ∈ K → C.map q ∈ g.source := fun {q} hq => by
    simp [g, C.map.map_source (hKC hq), C.map.left_inv (hKC hq), hK₀ hq,
      hKf (mem_image_of_mem _ hq)]
  have hg : ∀ {q}, q ∈ C.map.source → g (C.map q) = f (C₀.map q) := fun {q} hq => by
    simp [g, C.map.left_inv hq]
  have hold : ∀ {a : Circle → D.Surface}, range a ⊆ interior K →
      g '' range (C.map ∘ a) = f '' range (C₀.map ∘ a) := fun {a} ha => by
    rw [range_comp, range_comp, image_image, image_image]
    exact image_congr fun q hq => hg (hKC (interior_subset (ha hq)))
  refine
    { k_eq := rfl
      k_eq' := h.k_eq'
      contMDiffOn := ?_
      contMDiffOn_symm := ?_
      disjoint := h.disjoint.mono_left fun q hq => hq.1
      isOpen := h.isOpen
      lower_old := fun k => (hold (((subset_iUnion (fun j => range (D.lower j)) k).trans
        subset_union_left).trans hint)).trans (h.lower_old k)
      upper_old := fun k => (hold (((subset_iUnion (fun j => range (D.upper j)) k).trans
        subset_union_right).trans hint)).trans (h.upper_old k)
      lower_new := h.lower_new
      upper_new := h.upper_new
      inter_eq := h.inter_eq
      interior_eq := h.interior_eq
      isPreconnected := h.isPreconnected
      not_subset_compact := h.not_subset_compact
      exists_crossingCoord := h.exists_crossingCoord
      isCompact := hK.image_of_continuousOn (C.map.continuousOn.mono hKC)
      subset_source := image_subset_iff.2 fun q hq => hmem hq
      circles_subset := ?_
      base_of_notMem := fun p hp => ?_
      base_of_notMem' := fun p hp => ?_
      base_iff := fun p hp => ?_ }
  · refine (h.contMDiffOn.comp (C₀.contMDiffOn_omega.1.comp
      (C.contMDiffOn_omega.2.mono fun p hp => (hsrc hp).1) fun p hp => (hsrc hp).2.1)
      fun p hp => (hsrc hp).2.2).congr fun p hp => ?_
    simp [g]
  · have hsymm : ∀ {p}, p ∈ g.target →
        p ∈ f.target ∧ f.symm p ∈ C₀.map.target ∧ C₀.map.symm (f.symm p) ∈ C.map.source :=
      fun {p} hp => by simpa [g, and_assoc] using hp
    refine (C.contMDiffOn_omega.1.comp (C₀.contMDiffOn_omega.2.comp
      (h.contMDiffOn_symm.mono fun p hp => (hsymm hp).1) fun p hp => (hsymm hp).2.1)
      fun p hp => (hsymm hp).2.2).congr fun p hp => ?_
    simp [g]
  · have hsub : C.map '' (circleSet D.lower ∪ circleSet D.upper) ⊆ interior (C.map '' K) :=
      (image_mono hint).trans (interior_maximal (image_mono interior_subset)
        (C.map.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hKC)))
    simpa [circleSet, BalancedDiagram.Capping.lower, BalancedDiagram.Capping.upper, range_comp,
      image_union, image_iUnion] using hsub
  · by_cases ht : p ∈ C.map.target
    · rw [← C.map.right_inv ht, hbase (C.map.map_target ht)]
      exact hout fun hk => hp ⟨_, hk, C.map.right_inv ht⟩
    · exact mem_baseRegion_of_notMem_target C hs ht
  · by_cases hpf : p ∈ f.target
    · have hps : f.symm p ∈ f.source := f.map_target hpf
      rw [← f.right_inv hpf, h.base_iff _ hps]
      by_cases ht : f.symm p ∈ C₀.map.target
      · rw [← C₀.map.right_inv ht, hbase₀ (C₀.map.map_target ht)]
        refine hout fun hk => hp (Or.inl ?_)
        have := g.map_source (hmem hk)
        rwa [hg (hKC hk), C₀.map.right_inv ht, f.right_inv hpf] at this
      · exact mem_baseRegion_of_notMem_target C₀ hs ht
    · exact h.base_of_notMem' p fun hh => hh.elim hpf fun hw => hp (Or.inr hw)
  · obtain ⟨hpt, hp₀, hpf⟩ := hsrc hp
    have hgp : g p = f (C₀.map (C.map.symm p)) := by simp [g]
    rw [hgp, h.base_iff _ hpf, hbase₀ hp₀, ← hbase (C.map.map_target hpt), C.map.right_inv hpt]

open Based in
/-- **Cappings around the core of a split stabilisation have the same hat groups.** -/
theorem exists_core_hasSameHatGroups_of_isSplitStabilisation {D₁ : BalancedDiagram γ}
    [Nonempty D.Surface] [Nonempty D₁.Surface] {e : OpenPartialHomeomorph D.Surface D₁.Surface}
    {W : Set D₁.Surface} {σ τ : Option (Fin D.size) ≃ Fin D₁.size} {c : D₁.Surface}
    (h : FarFloer.Sutured.IsSplitStabilisation D D₁ e W σ τ c) (hW : IsCompact (closure W))
    (hD : D.IsAdmissible) (hD₁ : D₁.IsAdmissible) (hs : 0 < D.size) :
    ∃ K₀ : Set D.Surface, IsCompact K₀ ∧ ∀ {K K' : Set D.Surface} (C : D.Capping K)
      (C' : D.Capping K'), K₀ ⊆ C.map.source → K₀ ⊆ C'.map.source →
        HasSameHatGroups (cappedDiagram C hs) (cappedDiagram C' hs) := by
  have : T2Space D.Surface := D.t2Space_surface
  obtain ⟨K, hK, -, hKi, hKout, -⟩ := h.exists_core
  have hs₁ : 0 < D₁.size := (σ none).pos
  obtain ⟨C₀, C₁, f, W', c', K', hsplit⟩ :=
    exists_capped_splitStabilisation h hW hK isCompact_empty hs hs₁
  have hKs : K ⊆ C₀.map.source := C₀.subset_source
  set K₀ := K ∩ C₀.map ⁻¹' K'
  have hK₀ : IsCompact K₀ := hK.of_isClosed_subset
    ((C₀.map.continuousOn.mono hKs).preimage_isClosed_of_isClosed hK.isClosed
      hsplit.isCompact.isClosed) inter_subset_left
  have hint : circleSet D.lower ∪ circleSet D.upper ⊆ interior K₀ := fun q hq => by
    have hqK : q ∈ C₀.map ⁻¹' interior K' := by
      refine hsplit.circles_subset ?_
      simpa [circleSet, BalancedDiagram.Capping.lower, BalancedDiagram.Capping.upper, range_comp,
        image_union, image_iUnion] using mem_image_of_mem C₀.map hq
    refine mem_interior.2 ⟨interior K ∩ C₀.map ⁻¹' interior K', fun z hz =>
      ⟨interior_subset hz.1, interior_subset (s := K') hz.2⟩, ?_, hKi hq, hqK⟩
    exact (C₀.map.continuousOn.mono (interior_subset.trans hKs)).isOpen_inter_preimage
      isOpen_interior isOpen_interior
  have hout : K₀ᶜ ⊆ D.outerRegions := fun q hq => by
    by_cases hqK : q ∈ K
    · exact (map_mem_baseRegion_iff C₀ hs hK hKs hKout (hKs hqK)).1
        (hsplit.base_of_notMem _ fun hm => hq ⟨hqK, hm⟩)
    · exact hKout hqK
  refine ⟨K₀, hK₀, fun {K₁ K₂} C C' hC hC' => ?_⟩
  have key : ∀ {K₃ : Set D.Surface} (C₂ : D.Capping K₃), K₀ ⊆ C₂.map.source →
      HasSameHatGroups (cappedDiagram C₂ hs) (cappedDiagram C₁ hs₁) := fun C₂ hC₂ =>
    (isSplitStabilisation_of_core C₀ C₂ hs hsplit hK₀ (inter_subset_left.trans hKs) hC₂
      (image_subset_iff.2 fun q hq => hsplit.subset_source hq.2) hint hout).hasSameHatGroups
      (isAdmissible_cappedDiagram C₂ hs hD) (isAdmissible_cappedDiagram C₁ hs₁ hD₁)
  exact ⟨(key C hC).1.trans (key C' hC').2, (key C' hC').1.trans (key C hC).2⟩

end FarFloer.Sutured

end
