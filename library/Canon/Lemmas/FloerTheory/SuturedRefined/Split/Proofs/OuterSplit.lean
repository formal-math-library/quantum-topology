/-
The outer generators along a split stabilisation of balanced diagrams.
-/
import Canon.Lemmas.FloerTheory.SuturedCappings.Proofs.SplitCores
import Canon.Lemmas.FloerTheory.SuturedRefined.OuterSelection
import Canon.Lemmas.FloerTheory.SuturedRefined.Split.Proofs.CappedMap
import Canon.Lemmas.FloerTheory.SuturedRefined.Split.Proofs.SelectedPartners

/-!
# Outer generators of a split stabilisation

Let adding the new crossing to the image points keep whether a generator is outer.  On cappings
that form a split stabilisation whose map extends that of the surfaces the outer generators then
correspond, so they are selected partners.  Since one split stabilisation serves all cappings of
the smaller diagram around a core, these are partners of each other, and the group of the outer
generators passes in both directions.

## Main results

* `FarFloer.Sutured.hasSelectedPartners_cappedOuter_of_split`: cappings forming a split.
* `FarFloer.Sutured.hasOuterCore_of_isSplitStabilisation`: the core.
* `FarFloer.Sutured.exists_cappedOuter_split_partners`: cappings around any compact sets.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace
open Manifold3 (circleSet)
open FarFloer.Based (cappedDiagram isAdmissible_cappedDiagram map_mem_baseRegion_iff)

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} {D D₁ : BalancedDiagram γ}

/-- Adding the image crossings and the new one keeps whether a generator is outer. -/
def KeepsOuterAcrossSplit (S : DecomposingSurface γ) (D D₁ : BalancedDiagram γ)
    (e : D.Surface → D₁.Surface) (c : D₁.Surface) : Prop :=
  ∀ (x : D.Generator) (y : D₁.Generator),
    points (y : D₁.SymProduct) = c ::ₘ (points (x : D.SymProduct)).map e →
      (x ∈ outerGenerators S D ↔ y ∈ outerGenerators S D₁)

variable [Nonempty D.Surface] [Nonempty D₁.Surface]
  {e : OpenPartialHomeomorph D.Surface D₁.Surface}

/-- **Cappings that form a split stabilisation** whose map extends that of the surfaces on the
circles have selected partners on the outer generators. -/
theorem hasSelectedPartners_cappedOuter_of_split {c : D₁.Surface} (hD : D.IsAdmissible)
    (hD₁ : D₁.IsAdmissible) (hs : 0 < D.size) (hs₁ : 0 < D₁.size) {K : Set D.Surface}
    (C : D.Capping K) {K₁ : Set D₁.Surface} (C₁ : D₁.Capping K₁)
    {f : OpenPartialHomeomorph C.Closed C₁.Closed} {W : Set C₁.Closed}
    {σ τ : Option (Fin D.size) ≃ Fin D₁.size} {c' : C₁.Closed} {K' : Set C.Closed}
    (h : Based.IsSplitStabilisation (cappedDiagram C hs) (cappedDiagram C₁ hs₁) f W σ τ c' K')
    (hc : c' = C₁.map c)
    (hf : ∀ r ∈ circleSet D.lower ∪ circleSet D.upper, f (C.map r) = C₁.map (e r))
    (hold : circleSet D.lower ⊆ e.source ∧ e '' circleSet D.lower ⊆ circleSet D₁.lower)
    (hnew : c ∈ circleSet D₁.lower) (hclass : KeepsOuterAcrossSplit S D D₁ e c) :
    HasSelectedPartners (cappedDiagram C hs) (cappedDiagram C₁ hs₁) (cappedOuter S C hs)
        (cappedOuter S C₁ hs₁) ∧
      HasSelectedPartners (cappedDiagram C₁ hs₁) (cappedDiagram C hs) (cappedOuter S C₁ hs₁)
        (cappedOuter S C hs) := by
  refine hasSelectedPartners_of_split_points h (isAdmissible_cappedDiagram C hs hD)
    (isAdmissible_cappedDiagram C₁ hs₁ hD₁) (isClassClosed_cappedOuter C hs)
    (isClassClosed_cappedOuter C₁ hs₁) fun X Y hXY => ?_
  obtain ⟨x, rfl⟩ := C.generatorEquiv.surjective X
  obtain ⟨y, rfl⟩ := C₁.generatorEquiv.surjective Y
  have hx : ∀ r ∈ points (x : D.SymProduct), r ∈ circleSet D.lower := fun r hr => by
    obtain ⟨p, hp, hpx⟩ := x.2.1
    rw [← hpx] at hr
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hr
    exact mem_iUnion.2 ⟨k, hp k⟩
  have hy : ∀ r ∈ points (y : D₁.SymProduct), r ∈ C₁.map.source := fun r hr => by
    obtain ⟨p, hp, hpy⟩ := y.2.1
    rw [← hpy] at hr
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hr
    exact C₁.lower_mem_source k (hp k)
  have hL : circleSet D₁.lower ⊆ C₁.map.source := iUnion_subset C₁.lower_mem_source
  have hmaps : (points (y : D₁.SymProduct)).map C₁.map =
      (c ::ₘ (points (x : D.SymProduct)).map e).map C₁.map := by
    have h' : points (Stab.mapPoints D₁.size C₁.map y.1) =
        points (Stab.gluePoint f (Stab.mapPoints D.size C.map x.1, c')) := hXY
    rw [Stab.points_gluePoint, hc] at h'
    have hx' : ((points (x : D.SymProduct)).map C.map).map f =
        ((points (x : D.SymProduct)).map e).map C₁.map := by
      rw [Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun r hr => hf r (Or.inl (hx r hr))
    simpa [Stab.mapPoints, points_map, hx'] using h'
  have hmem : ∀ r ∈ c ::ₘ (points (x : D.SymProduct)).map e, r ∈ C₁.map.source := fun r hr => by
    rcases Multiset.mem_cons.1 hr with rfl | hr
    · exact hL hnew
    · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
      exact hL (hold.2 (mem_image_of_mem e (hx q hq)))
  have hpts : points (y : D₁.SymProduct) = c ::ₘ (points (x : D.SymProduct)).map e := by
    have hback : ∀ m : Multiset D₁.Surface, (∀ r ∈ m, r ∈ C₁.map.source) →
        (m.map C₁.map).map C₁.map.symm = m := fun m hm => by
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl fun r hr => C₁.map.left_inv (hm r hr)).trans
        (Multiset.map_id' m)
    rw [← hback _ hy, hmaps, hback _ hmem]
  exact (C.generatorEquiv.injective.mem_set_image).trans
    ((hclass x y hpts).trans C₁.generatorEquiv.injective.mem_set_image.symm)

variable {W : Set D₁.Surface} {σ τ : Option (Fin D.size) ≃ Fin D₁.size} {c : D₁.Surface}

omit [Nonempty D.Surface] [Nonempty D₁.Surface] in
/-- The circles of a split stabilisation that the points of generators lie on. -/
theorem split_circleSets (h : IsSplitStabilisation D D₁ e W σ τ c) :
    (circleSet D.lower ⊆ e.source ∧ e '' circleSet D.lower ⊆ circleSet D₁.lower) ∧
      c ∈ circleSet D₁.lower := by
  refine ⟨⟨iUnion_subset fun k => (h.lower_old k).1, ?_⟩,
    mem_iUnion.2 ⟨σ none, (h.inter_eq ▸ mem_singleton c :
      c ∈ range (D₁.lower (σ none)) ∩ range (D₁.upper (τ none))).1⟩⟩
  rw [circleSet, image_iUnion]
  exact iUnion_subset fun k => (h.lower_old k).2.subset.trans
    (subset_iUnion (fun j => range (D₁.lower j)) _)

/-- **Cappings around any compact sets** of the two diagrams of a split stabilisation have
selected partners on the outer generators. -/
theorem exists_cappedOuter_split_partners (h : IsSplitStabilisation D D₁ e W σ τ c)
    (hW : IsCompact (closure W)) (hclass : KeepsOuterAcrossSplit S D D₁ e c)
    (hD : D.IsAdmissible) (hD₁ : D₁.IsAdmissible) (hs : 0 < D.size) (hs₁ : 0 < D₁.size)
    {K : Set D.Surface} (hK : IsCompact K) {K₁ : Set D₁.Surface} (hK₁ : IsCompact K₁) :
    ∃ (C : D.Capping K) (C₁ : D₁.Capping K₁),
      HasSelectedPartners (cappedDiagram C hs) (cappedDiagram C₁ hs₁) (cappedOuter S C hs)
          (cappedOuter S C₁ hs₁) ∧
        HasSelectedPartners (cappedDiagram C₁ hs₁) (cappedDiagram C hs) (cappedOuter S C₁ hs₁)
          (cappedOuter S C hs) := by
  obtain ⟨C, C₁, f, W', c', K', hsplit, hc, hf⟩ :=
    exists_capped_splitStabilisation_map h hW hK hK₁ hs hs₁
  exact ⟨C, C₁, hasSelectedPartners_cappedOuter_of_split hD hD₁ hs hs₁ C C₁ hsplit hc hf
    (split_circleSets h).1 (split_circleSets h).2 hclass⟩

omit [Nonempty D.Surface] in
/-- **The core of a split stabilisation.**  The cappings of the smaller diagram around its core
are selected partners of each other on the outer generators. -/
theorem hasOuterCore_of_isSplitStabilisation (h : IsSplitStabilisation D D₁ e W σ τ c)
    (hW : IsCompact (closure W)) (hclass : KeepsOuterAcrossSplit S D D₁ e c)
    (hD : D.IsAdmissible) (hD₁ : D₁.IsAdmissible) : HasOuterCore S D := by
  intro _ hs
  have : T2Space D.Surface := D.t2Space_surface
  obtain ⟨K, hK, -, hKi, hKout, -⟩ := h.exists_core
  have hs₁ : 0 < D₁.size := (σ none).pos
  obtain ⟨C₀, C₁, f, W', c', K', hsplit, hc, hf⟩ :=
    exists_capped_splitStabilisation_map h hW hK isCompact_empty hs hs₁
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
  refine ⟨K₀, hK₀, fun {K₂ K₃} C C' hC hC' => ?_⟩
  have key : ∀ {K₄ : Set D.Surface} (C₂ : D.Capping K₄), K₀ ⊆ C₂.map.source →
      HasSelectedPartners (cappedDiagram C₂ hs) (cappedDiagram C₁ hs₁) (cappedOuter S C₂ hs)
          (cappedOuter S C₁ hs₁) ∧
        HasSelectedPartners (cappedDiagram C₁ hs₁) (cappedDiagram C₂ hs) (cappedOuter S C₁ hs₁)
          (cappedOuter S C₂ hs) := fun C₂ hC₂ => by
    refine hasSelectedPartners_cappedOuter_of_split hD hD₁ hs hs₁ C₂ C₁
      (isSplitStabilisation_of_core C₀ C₂ hs hsplit hK₀ (inter_subset_left.trans hKs) hC₂
        (image_subset_iff.2 fun q hq => hsplit.subset_source hq.2) hint hout) hc
      (fun r hr => ?_) (split_circleSets h).1 (split_circleSets h).2 hclass
    simp [C₂.map.left_inv (hC₂ (interior_subset (hint hr))), hf r hr]
  exact (key C hC).1.trans (key C' hC').2

end FarFloer.Sutured

end
