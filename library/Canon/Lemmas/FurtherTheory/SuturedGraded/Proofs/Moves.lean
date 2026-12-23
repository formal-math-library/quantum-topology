/-
Lemmas only: isotopies and handleslides carry the groups of the chosen generators.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.SmallMoves
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.ThinSlides
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.Proofs.SameCurves
import Canon.Lemmas.FloerTheory.SuturedRefined.Moves.Proofs.Carried
import Canon.Lemmas.FloerTheory.SuturedRefined.Slide.Proofs.LowerClasses

/-!
# Isotopies and handleslides carry the groups of chosen generators

On a capping of the new diagram the circles of the old one and those of the new one are inner
pairs, realised by the two diagrams.  The relation of inner pairs for the generators with
structures in a given set holds for small moves and thin slides, so it holds between the two
pairs, and the cappings of the new diagram have partners among those of the old.

## Main results

* `FurtherTheory.SuturedGraded.isInnerMoveRelation_relatedIn`: the relation can be traced.
* `FurtherTheory.SuturedGraded.pairIn_own`: the chosen generators of a capping.
* `FurtherTheory.SuturedGraded.carriesGroupsIn_of_move`: isotopies and handleslides.
-/

noncomputable section

open Set Function HeegaardFloer FloerAnalysis FarFloer FarFloer.Sutured FarFloer.Sutured.Nodes
open Manifold3 (circleSet)
open _root_.Sutured (SuturedManifold BalancedDiagram)
open FarFloer.Based (cappedDiagram isAdmissible_cappedDiagram)
open FarFloer.Based.Isotopy (withCircles circleSet_eq_of_range)
open SymmetricProductSpace (points)
open scoped Manifold ContDiff

namespace FurtherTheory.SuturedGraded

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {O : Set γ.Spinc} {D D' : BalancedDiagram γ}
  {K : Set D.Surface} {C : D.Capping K} {hs : 0 < D.size}

section Field

variable (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
  A.HasClassAt P s → B.HasClassAt P s)

/-- **The relation of inner pairs can be traced**, the chosen generators not depending on fields. -/
theorem isInnerMoveRelation_relatedIn (O : Set γ.Spinc) (C : D.Capping K)
    (hs : 0 < D.size)
    (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
      A.HasClassAt P s → B.HasClassAt P s) :
    IsInnerMoveRelation C.map.targetᶜ (RelatedIn O (C := C) (hs := hs)) := by
  refine ⟨RelatedIn.symm, RelatedIn.trans, fun {p q} hp hq h₁ h₂ => ?_⟩
  have c₁ := circleSet_eq_of_range h₁
  have c₂ := circleSet_eq_of_range h₂
  have hmem : ∀ (x : (withCircles hp.lower hp.upper hp.crosses).Generator)
      (y : (withCircles hq.lower hq.upper hq.crosses).Generator),
      y.1 = x.1 → (x ∈ pairIn O hp ↔ y ∈ pairIn O hq) := fun x y hxy =>
    ⟨fun h E hE r hr => h E (hE.congr c₁.symm c₂.symm) r (hr.trans hxy),
      fun h E hE r hr => h E (hE.congr c₁ c₂) r (hr.trans hxy.symm)⟩
  refine ⟨hp, hq, ⟨fun ⟨E, hE⟩ => ⟨E, hE.congr c₁ c₂⟩,
    fun ⟨E, hE⟩ => ⟨E, hE.congr c₁.symm c₂.symm⟩⟩, fun E _ => ?_⟩
  refine hasSelectedPartners_of_isPointedDiffeomorphism
    (P := withCircles hp.lower hp.upper hp.crosses)
    (Q := withCircles hq.lower hq.upper hq.crosses)
    (Diffeomorph.refl 𝓘(ℝ, ℂ) C.Closed ∞) hp.admissible hq.admissible
    ⟨((cappedDiagram C hs).isPointedDiffeomorphism_refl).1, ?_, ?_, by simp⟩
    (isClassClosed_pairIn hfield hp) (isClassClosed_pairIn hfield hq)
    fun x y hxy => hmem x y (SymmetricProductSpace.ext ?_)
  · exact h₁
  · exact h₂
  · exact hxy.trans (Multiset.map_id _)

include hfield in
/-- **On a capping the chosen generators of the pair of the diagram are those of the diagram.** -/
theorem pairIn_own [Nonempty D.Surface] (C : D.Capping K) (hs : 0 < D.size)
    (hD : D.IsAdmissible) :
    pairIn O (isInnerPair_own C hs hD) = cappedIn O C hs := by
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
    (hrel : RelatedIn O (carriedPair e hsz C h') (C.lower, C.upper)) :
    ∃ C₀ : D.Capping K,
      HasSelectedPartners (cappedDiagram C h') (cappedDiagram C₀ h) (cappedIn O C h')
          (cappedIn O C₀ h) ∧
        HasSelectedPartners (cappedDiagram C₀ h) (cappedDiagram C h') (cappedIn O C₀ h)
          (cappedIn O C h') := by
  obtain ⟨hp, hq, -, hrel⟩ := hrel
  have hKC : e '' K ⊆ C.map.source := (image_mono subset_union_left).trans hsrc
  have hcirc : ∀ i, range (e ∘ D.lower i) ∪ range (e ∘ D.upper i) ⊆ C.map.source := fun i => by
    rw [range_comp e, range_comp e, ← image_union]
    exact (image_mono (subset_union_of_subset_right
      (subset_iUnion (fun i => range (D.lower i) ∪ range (D.upper i)) i) K)).trans hsrc
  have hreal := isRealisedBy_carried e he hrange hsz C h' hcirc
  obtain ⟨C₀, b₁, b₂⟩ := exists_capping_pairIn (O := O) hfield hp hreal h hK fun x hx =>
    ⟨e x, hKC (mem_image_of_mem e hx), he x⟩
  obtain ⟨r₁, r₂⟩ := hrel D hreal
  have hown : pairIn O hq = cappedIn O C h' := pairIn_own hfield C h' hD'
  rw [hown] at r₁ r₂
  exact ⟨C₀, r₂.trans b₁, b₂.trans r₁⟩

end Field

/-- Classes of crossings of a balanced manifold depend on the curves only. -/
theorem hasClassAt_of_sameCurves (hγ : γ.IsBalanced) {A B : BalancedDiagram γ} (h : A.SameCurves B)
    {P : Set M} {s : γ.Spinc} (hs : A.HasClassAt P s) : B.HasClassAt P s :=
  (hasClassAt_iff_of_sameCurves hγ h).1 hs

/-- **An isotopy carries the groups.** -/
theorem carriesGroupsIn_of_isIsotopy (hγ : γ.IsBalanced) (hiso : BalancedDiagram.IsIsotopy D D')
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) : CarriesGroupsIn O D D' := by
  have hfield := @hasClassAt_of_sameCurves _ _ _ _ _ _ _ _ hγ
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
  exact exists_capping_of_related hfield h h' hD' e he hiso.2.1 hsz hK C hTC
    ((isInnerMoveRelation_relatedIn O C h' hfield).of_isotopic
      (isInnerTranslateInvariant_relatedIn hfield) (isInnerFingerInvariant_relatedIn hfield)
      (isInnerTranslateInvariant_swapRel_relatedIn hfield)
      (isInnerFingerInvariant_swapRel_relatedIn hfield) hX hXp hwX hw hp hq ha hc)

/-- **A handleslide carries the groups.** -/
theorem carriesGroupsIn_of_isHandleslide (hγ : γ.IsBalanced)
    (hslide : BalancedDiagram.IsHandleslide D D') (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) :
    CarriesGroupsIn O D D' := by
  have hfield := @hasClassAt_of_sameCurves _ _ _ _ _ _ _ _ hγ
  have hl : HasLowerThinSlideClasses γ := hasLowerThinSlideClasses hfield
  have hu : HasUpperThinSlideClasses γ := hasUpperThinSlideClasses_of_lower γ.isReversal_reversed
    (hasLowerThinSlideClasses fun he => hasClassAt_congr_reversal γ.isReversal_reversed hfield he)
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
  refine exists_capping_of_related (O := O) hfield h h' hD' e he hslide.2.1 hsz hK C hTC ?_
  have hR := isInnerMoveRelation_relatedIn O C h' hfield
  rcases hsl with ⟨hup, hlo⟩ | ⟨hlo, hup⟩
  · exact hR.of_lowerSlide (isInnerTranslateInvariant_relatedIn hfield)
      (isInnerFingerInvariant_relatedIn hfield) (isInnerTranslateInvariant_swapRel_relatedIn hfield)
      (isInnerFingerInvariant_swapRel_relatedIn hfield)
      (isInnerThinSlideInvariant_swapRel_relatedIn hfield hl) hX hXp hwX hw hp hq hup hlo
  · exact hR.of_upperSlide (isInnerTranslateInvariant_relatedIn hfield)
      (isInnerFingerInvariant_relatedIn hfield) (isInnerTranslateInvariant_swapRel_relatedIn hfield)
      (isInnerFingerInvariant_swapRel_relatedIn hfield)
      (isInnerThinSlideInvariant_relatedIn hfield hu) hX hXp hwX hw hp hq hlo hup

/-- **A move carries the groups both ways.** -/
theorem carriesGroupsIn_of_move (hγ : γ.IsBalanced)
    (h : BalancedDiagram.IsIsotopy D D' ∨ BalancedDiagram.IsHandleslide D D')
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) :
    CarriesGroupsIn O D D' ∧ CarriesGroupsIn O D' D := by
  rcases h with h | h
  · exact ⟨carriesGroupsIn_of_isIsotopy hγ h hD hD',
      carriesGroupsIn_of_isIsotopy hγ h.symm hD' hD⟩
  · exact ⟨carriesGroupsIn_of_isHandleslide hγ h hD hD',
      carriesGroupsIn_of_isHandleslide hγ h.symm hD' hD⟩

end FurtherTheory.SuturedGraded

end
