/-
Lemmas only: isotopies and handleslides carry the groups of the outer generators.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.Diffeo.Proofs.PairBridge
import Canon.Lemmas.FloerTheory.SuturedRefined.Diffeo.Proofs.SelectedPartners
import Canon.Lemmas.FloerTheory.SuturedRefined.Nodes.OuterPairs
import Canon.Lemmas.FloerTheory.SuturedRefined.Nodes.Proofs.Capped
import Canon.Lemmas.FloerTheory.SuturedRefined.Nodes.Slide
import Canon.Lemmas.FloerTheory.SuturedRefined.OuterSelection
import Canon.Lemmas.Sutured.Moves.MoveAlgebra

/-!
# Isotopies and handleslides of balanced diagrams carry the outer groups

On a capping of the new diagram the circles of the old one and those of the new one are inner
pairs, realised by the two diagrams.  The relation of inner pairs by selected partners on outer
generators does not see parametrisations, so when it holds for the small moves and thin slides it
holds between the two pairs, and the cappings of the new diagram have partners among those of the
old.

## Main results

* `FarFloer.Sutured.Nodes.isInnerMoveRelation_outerRelated`: the relation can be traced.
* `FarFloer.Sutured.Nodes.pairOuter_own`: the outer generators of a capping.
* `FarFloer.Sutured.Nodes.carriesOuterGroups_of_isIsotopy`,
  `FarFloer.Sutured.Nodes.carriesOuterGroups_of_isHandleslide`: the two moves.
* `FarFloer.Sutured.Nodes.carriesOuterGroups_of_move`: both directions.
-/

noncomputable section

open Set Function HeegaardFloer FloerAnalysis
open Manifold3 (circleSet)
open _root_.Sutured (SuturedManifold BalancedDiagram DecomposingSurface)
open FarFloer.Based (cappedDiagram isAdmissible_cappedDiagram)
open FarFloer.Based.Isotopy (withCircles circleSet_eq_of_range)
open SymmetricProductSpace (points)
open scoped Manifold ContDiff

namespace FarFloer.Sutured.Nodes

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} {D D' : BalancedDiagram γ}
  {K : Set D.Surface} {C : D.Capping K} {hs : 0 < D.size}

/-- Realisation depends on the circles as point sets. -/
theorem IsRealisedBy.congr {p q : CirclePair (cappedDiagram C hs)} {E : BalancedDiagram γ}
    (h : IsRealisedBy p E) (h₁ : circleSet p.1 = circleSet q.1)
    (h₂ : circleSet p.2 = circleSet q.2) : IsRealisedBy q E :=
  ⟨h.range_inclusion, h₁ ▸ h.lower, h₂ ▸ h.upper⟩

/-- **The relation of inner pairs can be traced**, the outer generators not depending on fields. -/
theorem isInnerMoveRelation_outerRelated (S : DecomposingSurface γ) (C : D.Capping K)
    (hs : 0 < D.size)
    (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
      A.HasClassAt P s → B.HasClassAt P s) :
    IsInnerMoveRelation C.map.targetᶜ (OuterRelated S (C := C) (hs := hs)) := by
  refine ⟨OuterRelated.symm, OuterRelated.trans, fun {p q} hp hq h₁ h₂ => ?_⟩
  have c₁ := circleSet_eq_of_range h₁
  have c₂ := circleSet_eq_of_range h₂
  have hmem : ∀ (x : (withCircles hp.lower hp.upper hp.crosses).Generator)
      (y : (withCircles hq.lower hq.upper hq.crosses).Generator),
      y.1 = x.1 → (x ∈ pairOuter S hp ↔ y ∈ pairOuter S hq) := fun x y hxy =>
    ⟨fun h E hE r hr => h E (hE.congr c₁.symm c₂.symm) r (hr.trans hxy),
      fun h E hE r hr => h E (hE.congr c₁ c₂) r (hr.trans hxy.symm)⟩
  refine ⟨hp, hq, ⟨fun ⟨E, hE⟩ => ⟨E, hE.congr c₁ c₂⟩,
    fun ⟨E, hE⟩ => ⟨E, hE.congr c₁.symm c₂.symm⟩⟩, fun E _ => ?_⟩
  refine hasSelectedPartners_of_isPointedDiffeomorphism
    (P := withCircles hp.lower hp.upper hp.crosses)
    (Q := withCircles hq.lower hq.upper hq.crosses)
    (Diffeomorph.refl 𝓘(ℝ, ℂ) C.Closed ∞) hp.admissible hq.admissible
    ⟨((cappedDiagram C hs).isPointedDiffeomorphism_refl).1, ?_, ?_, by simp⟩
    (isClassClosed_pairOuter hfield hp) (isClassClosed_pairOuter hfield hq)
    fun x y hxy => hmem x y (SymmetricProductSpace.ext ?_)
  · exact h₁
  · exact h₂
  · exact hxy.trans (Multiset.map_id _)

section Own

variable (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
  A.HasClassAt P s → B.HasClassAt P s)

/-- A diagram realises its own pair on each of its cappings. -/
theorem isRealisedBy_own (C : D.Capping K) (hs : 0 < D.size) :
    IsRealisedBy (C := C) (hs := hs) (C.lower, C.upper) D := by
  have key : ∀ c : Fin D.size → Circle → D.Surface, (∀ i, range (c i) ⊆ C.map.source) →
      C.map.symm '' circleSet (fun i => C.map ∘ c i) = circleSet c := fun c hc => by
    simp only [circleSet, image_iUnion, range_comp]
    exact iUnion_congr fun i => C.map.symm_image_image_of_subset_source (hc i)
  exact ⟨rfl, (congrArg (D.inclusion '' ·) (key D.lower C.lower_mem_source)).symm,
    (congrArg (D.inclusion '' ·) (key D.upper C.upper_mem_source)).symm⟩

include hfield in
/-- **On a capping the outer generators of the pair of the diagram are those of the diagram.** -/
theorem pairOuter_own [Nonempty D.Surface] (C : D.Capping K) (hs : 0 < D.size)
    (hD : D.IsAdmissible) :
    pairOuter S (isInnerPair_own C hs hD) = cappedOuter S C hs := by
  ext z
  obtain ⟨x, rfl⟩ := C.generatorEquiv.surjective z
  refine Iff.trans ?_ C.generatorEquiv.injective.mem_set_image.symm
  obtain ⟨r, hr, hrx⟩ := x.2.1
  have hsrc : ∀ k, r k ∈ C.map.source := fun k => C.lower_mem_source k (hr k)
  have hval : SymmetricProductSpace.map C.map x.1 =
      (SymmetricProductSpace.mk (C.map ∘ r) : SymmetricProductSpace C.Closed D.size) := by
    rw [← hrx, SymmetricProductSpace.map_mk]
  have hback : ∀ k, C.map.symm (C.map (r k)) = r k := fun k => C.map.left_inv (hsrc k)
  constructor
  · intro h s hxs
    have hP : range (D.inclusion ∘ C.map.symm ∘ C.map ∘ r) = range (D.inclusion ∘ r) :=
      congrArg range (funext fun k => congrArg D.inclusion (hback k))
    exact h D (isRealisedBy_own C hs) (C.map ∘ r) hval.symm s ⟨x, r, hrx, hP.symm, hxs⟩
  · intro h E hE q hq s hEs
    have hown := isRealisedBy_own C hs
    obtain ⟨x', r', hr', hP, hs'⟩ := hfield ⟨hE.range_inclusion.symm,
      hown.lower.trans hE.lower.symm, hown.upper.trans hE.upper.symm⟩ hEs
    obtain ⟨r'', hr'', hx''⟩ := x'.2.1
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1
      ((hq.trans hval).symm : SymmetricProductSpace.mk (C.map ∘ r) =
        (SymmetricProductSpace.mk q : SymmetricProductSpace C.Closed D.size))
    obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hx''.trans hr'.symm)
    have hr₂ : r'' = r := by
      funext k
      have hmem : D.inclusion (r'' k) ∈ range (D.inclusion ∘ C.map.symm ∘ (C.map ∘ r) ∘ σ) :=
        hP ▸ ⟨τ.symm k, by simp⟩
      obtain ⟨j, hj⟩ := hmem
      have hj' : r (σ j) = r'' k :=
        D.isEmbedding.injective ((congrArg D.inclusion (hback (σ j))).symm.trans hj)
      have hjk : σ j = k := by
        by_contra hne
        exact disjoint_left.1 (D.lower_pairwise_disjoint hne) (hr (σ j))
          (hj'.symm ▸ hr'' k)
      rw [← hj', hjk]
    obtain rfl : x' = x := Subtype.ext (by rw [← hx'', hr₂, hrx])
    exact h s hs'

end Own

/-- A diagram with the same surface realises the pair that it carries. -/
theorem isRealisedBy_carried (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface)
    (he : ∀ x, D'.inclusion (e x) = D.inclusion x)
    (hrange : range D'.inclusion = range D.inclusion) (hsz : D'.size = D.size)
    {L : Set D'.Surface} (C : D'.Capping L) (hs' : 0 < D'.size)
    (hcirc : ∀ i, range (e ∘ D.lower i) ∪ range (e ∘ D.upper i) ⊆ C.map.source) :
    IsRealisedBy (carriedPair e hsz C hs') D := by
  have key : ∀ c : Fin D.size → Circle → D.Surface, (∀ i, range (e ∘ c i) ⊆ C.map.source) →
      D.inclusion '' circleSet c = D'.inclusion ''
        (C.map.symm '' circleSet (fun i => C.map ∘ e ∘ c (Fin.cast hsz i))) := fun c hc => by
    have h : C.map.symm '' circleSet (fun i => C.map ∘ e ∘ c (Fin.cast hsz i)) =
        e '' circleSet c := by
      rw [circleSet, circleSet, image_iUnion, image_iUnion,
        ← (finCongr hsz).surjective.iUnion_comp fun i => e '' range (c i)]
      refine iUnion_congr fun i => ?_
      rw [range_comp C.map]
      exact (C.map.toPartialEquiv.symm_image_image_of_subset_source (hc _)).trans (range_comp e _)
    rw [h, image_image]
    exact (image_congr fun x _ => he x).symm
  exact ⟨hrange.symm, key _ fun i => subset_union_left.trans (hcirc i),
    key _ fun i => subset_union_right.trans (hcirc i)⟩

section Moves

variable
  (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
    A.HasClassAt P s → B.HasClassAt P s)
  (htr : ∀ {E : BalancedDiagram γ} {L : Set E.Surface} (C : E.Capping L) (hs : 0 < E.size),
    IsInnerTranslateInvariant C.map.targetᶜ (OuterRelated S (C := C) (hs := hs)))
  (hfi : ∀ {E : BalancedDiagram γ} {L : Set E.Surface} (C : E.Capping L) (hs : 0 < E.size),
    IsInnerFingerInvariant C.map.targetᶜ (OuterRelated S (C := C) (hs := hs)))
  (htr' : ∀ {E : BalancedDiagram γ} {L : Set E.Surface} (C : E.Capping L) (hs : 0 < E.size),
    IsInnerTranslateInvariant C.map.targetᶜ (swapRel (OuterRelated S (C := C) (hs := hs))))
  (hfi' : ∀ {E : BalancedDiagram γ} {L : Set E.Surface} (C : E.Capping L) (hs : 0 < E.size),
    IsInnerFingerInvariant C.map.targetᶜ (swapRel (OuterRelated S (C := C) (hs := hs))))
  (hthin : ∀ {E : BalancedDiagram γ} {L : Set E.Surface} (C : E.Capping L) (hs : 0 < E.size),
    IsInnerThinSlideInvariant C.map.targetᶜ (OuterRelated S (C := C) (hs := hs)))
  (hthin' : ∀ {E : BalancedDiagram γ} {L : Set E.Surface} (C : E.Capping L) (hs : 0 < E.size),
    IsInnerThinSlideInvariant C.map.targetᶜ (swapRel (OuterRelated S (C := C) (hs := hs))))

include hfield in
/-- **A capping whose two pairs are related has a partner** around any compact set of the old
diagram that it holds. -/
theorem exists_capping_of_related [Nonempty D.Surface] [Nonempty D'.Surface] (h : 0 < D.size)
    (h' : 0 < D'.size) (hD' : D'.IsAdmissible)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface)
    (he : ∀ x, D'.inclusion (e x) = D.inclusion x)
    (hrange : range D'.inclusion = range D.inclusion) (hsz : D'.size = D.size)
    {K : Set D.Surface} (hK : IsCompact K) {L : Set D'.Surface} (C : D'.Capping L)
    (hsrc : e '' (K ∪ ⋃ i, range (D.lower i) ∪ range (D.upper i)) ⊆ C.map.source)
    (hrel : OuterRelated S (carriedPair e hsz C h') (C.lower, C.upper)) :
    ∃ C₀ : D.Capping K,
      HasSelectedPartners (cappedDiagram C h') (cappedDiagram C₀ h) (cappedOuter S C h')
          (cappedOuter S C₀ h) ∧
        HasSelectedPartners (cappedDiagram C₀ h) (cappedDiagram C h') (cappedOuter S C₀ h)
          (cappedOuter S C h') := by
  obtain ⟨hp, hq, -, hrel⟩ := hrel
  have hKC : e '' K ⊆ C.map.source := (image_mono subset_union_left).trans hsrc
  have hcirc : ∀ i, range (e ∘ D.lower i) ∪ range (e ∘ D.upper i) ⊆ C.map.source := fun i => by
    rw [range_comp e, range_comp e, ← image_union]
    exact (image_mono (subset_union_of_subset_right
      (subset_iUnion (fun i => range (D.lower i) ∪ range (D.upper i)) i) K)).trans hsrc
  have hreal := isRealisedBy_carried e he hrange hsz C h' hcirc
  obtain ⟨C₀, b₁, b₂⟩ := exists_capping_pairOuter (S := S) hfield hp hreal h hK fun x hx =>
    ⟨e x, hKC (mem_image_of_mem e hx), he x⟩
  obtain ⟨r₁, r₂⟩ := hrel D hreal
  have hown : pairOuter S hq = cappedOuter S C h' := pairOuter_own hfield C h' hD'
  rw [hown] at r₁ r₂
  exact ⟨C₀, r₂.trans b₁, b₂.trans r₁⟩

include hfield htr hfi htr' hfi' in
/-- **An isotopy carries the outer groups.** -/
theorem carriesOuterGroups_of_isIsotopy (hiso : BalancedDiagram.IsIsotopy D D')
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) : CarriesOuterGroups S D D' := by
  intro _ _ h h' K hK
  obtain ⟨hsz, e, -, he, L, hL, hcap⟩ := exists_inner_isotopy hiso hD hD'
  set T : Set D'.Surface := e '' (K ∪ ⋃ i, range (D.lower i) ∪ range (D.upper i))
  have hT : IsCompact T := (hK.union (isCompact_iUnion fun i =>
    (isCompact_range (D.lower_isSmoothEmbedding i).contMDiff.continuous).union
      (isCompact_range (D.upper_isSmoothEmbedding i).contMDiff.continuous))).image e.continuous
  refine ⟨L ∪ T, hL.union hT, fun {L'} C hL' hsub => ?_⟩
  obtain ⟨hp, hq, ha, hc⟩ := hcap C hL' (subset_union_left.trans hsub) h'
  obtain ⟨hX, hXp, hwX, hw⟩ := cap_spec C h'
  have hTC : T ⊆ C.map.source := (subset_union_right.trans hsub).trans C.subset_source
  obtain ⟨C₀, hC₀⟩ := exists_capping_of_related hfield h h' hD' e he hiso.2.1 hsz hK C
    hTC
    ((isInnerMoveRelation_outerRelated S C h' hfield).of_isotopic (htr C h') (hfi C h')
      (htr' C h') (hfi' C h') hX hXp hwX hw hp hq ha hc)
  exact ⟨C₀, hC₀⟩

include hfield htr hfi htr' hfi' hthin hthin' in
/-- **A handleslide carries the outer groups.** -/
theorem carriesOuterGroups_of_isHandleslide (hslide : BalancedDiagram.IsHandleslide D D')
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) : CarriesOuterGroups S D D' := by
  intro _ _ h h' K hK
  obtain ⟨hsz, e, -, he, L, hL, hcap⟩ := exists_inner_handleslide hslide hD hD'
  set T : Set D'.Surface := e '' (K ∪ ⋃ i, range (D.lower i) ∪ range (D.upper i))
  have hT : IsCompact T := (hK.union (isCompact_iUnion fun i =>
    (isCompact_range (D.lower_isSmoothEmbedding i).contMDiff.continuous).union
      (isCompact_range (D.upper_isSmoothEmbedding i).contMDiff.continuous))).image e.continuous
  refine ⟨L ∪ T, hL.union hT, fun {L'} C hL' hsub => ?_⟩
  obtain ⟨hp, hq, hsl⟩ := hcap C hL' (subset_union_left.trans hsub) h'
  obtain ⟨hX, hXp, hwX, hw⟩ := cap_spec C h'
  have hTC : T ⊆ C.map.source := (subset_union_right.trans hsub).trans C.subset_source
  have hR := isInnerMoveRelation_outerRelated S C h' hfield
  obtain ⟨C₀, hC₀⟩ := exists_capping_of_related hfield h h' hD' e he hslide.2.1 hsz hK C
    hTC
    (by
      rcases hsl with ⟨hu, hl⟩ | ⟨hl, hu⟩
      · exact hR.of_lowerSlide (htr C h') (hfi C h') (htr' C h') (hfi' C h') (hthin' C h') hX hXp
          hwX hw hp hq hu hl
      · exact hR.of_upperSlide (htr C h') (hfi C h') (htr' C h') (hfi' C h') (hthin C h') hX hXp
          hwX hw hp hq hl hu)
  exact ⟨C₀, hC₀⟩

include hfield htr hfi htr' hfi' hthin hthin' in
/-- **A move carries the outer groups both ways.** -/
theorem carriesOuterGroups_of_move
    (h : BalancedDiagram.IsIsotopy D D' ∨ BalancedDiagram.IsHandleslide D D')
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) :
    CarriesOuterGroups S D D' ∧ CarriesOuterGroups S D' D := by
  rcases h with h | h
  · exact ⟨carriesOuterGroups_of_isIsotopy hfield htr hfi htr' hfi' h hD hD',
      carriesOuterGroups_of_isIsotopy hfield htr hfi htr' hfi' h.symm hD' hD⟩
  · exact ⟨carriesOuterGroups_of_isHandleslide hfield htr hfi htr' hfi' hthin
        hthin' h hD hD',
      carriesOuterGroups_of_isHandleslide hfield htr hfi htr' hfi' hthin hthin'
        h.symm hD' hD⟩

end Moves

end FarFloer.Sutured.Nodes

end
