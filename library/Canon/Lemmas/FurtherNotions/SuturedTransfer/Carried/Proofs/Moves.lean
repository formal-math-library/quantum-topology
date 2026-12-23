/-
Isotopies and handleslides carry the twisted groups of the chosen generators.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.Moves
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.SmallMoves
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.ThinSlides

/-!
# Isotopies and handleslides carry twisted groups

On a capping of the new diagram the circles of the old one and those of the new one are inner
pairs, realised by the two diagrams.  The relation of inner pairs that keeps the groups of twisted
systems on chosen generators holds for small moves and thin slides, so it holds between the two
pairs, and the cappings of the new diagram have the twisted groups of cappings of the old.

## Main results

* `FurtherNotions.SuturedTransfer.isInnerMoveRelation_twistRelatedIn`: the relation can be traced.
* `FurtherNotions.SuturedTransfer.pairRule_own`: the rule of the pair of a capping.
* `FurtherNotions.SuturedTransfer.carriesTwistedGroups_of_move`: isotopies and handleslides.
-/

noncomputable section

open Set Function HeegaardFloer FloerAnalysis FarFloer FarFloer.Sutured FarFloer.Sutured.Nodes
open FurtherTheory.SuturedGraded
open Manifold3 (circleSet)
open _root_.Sutured (SuturedManifold BalancedDiagram)
open FarFloer.Based (cappedDiagram isAdmissible_cappedDiagram)
open FarFloer.Based.Isotopy (withCircles circleSet_eq_of_range)
open SymmetricProductSpace (points)
open scoped Manifold ContDiff

namespace FurtherNotions.SuturedTransfer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {O : Set γ.Spinc} {D D' : BalancedDiagram γ}
  {K : Set D.Surface} {C : D.Capping K} {hs : 0 < D.size}

/-- **The rule of the pair of a capping** is the rule of the capping. -/
theorem pairRule_own [Nonempty D.Surface] (C : D.Capping K) (hs : 0 < D.size)
    (hD : D.IsAdmissible) : pairRule (isInnerPair_own C hs hD) = cappedCharRule C hs := by
  have hD₀ : ∀ f : D.Surface → ℤ, extend D.inclusion f 0 ∘ D.inclusion = f := fun f =>
    funext fun x => D.isEmbedding.injective.extend_apply f 0 x
  funext χ F ε
  refine propext ((pairRule_iff _ (isRealisedBy_own C hs) χ).trans ?_)
  simp only [hD₀]
  rfl

section Field

variable (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
  A.HasClassAt P s → B.HasClassAt P s)

/-- **The relation of inner pairs can be traced**, the chosen generators not depending on fields. -/
theorem isInnerMoveRelation_twistRelatedIn (O : Set γ.Spinc) (C : D.Capping K)
    (hs : 0 < D.size)
    (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
      A.HasClassAt P s → B.HasClassAt P s) :
    IsInnerMoveRelation C.map.targetᶜ (TwistRelatedIn O (C := C) (hs := hs)) := by
  refine ⟨TwistRelatedIn.symm, TwistRelatedIn.trans, fun {p q} hp hq h₁ h₂ => ?_⟩
  have key : ∀ {p q : CirclePair (cappedDiagram C hs)}
      (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
      (hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ q)
      (h₁ : range (range ∘ p.1) = range (range ∘ q.1))
      (h₂ : range (range ∘ p.2) = range (range ∘ q.2)) (E) (hE : IsRealisedBy q E),
      KeepsTwistedGroups (pairRule hp) (pairIn O hp) (pairRule hq) (pairIn O hq) := by
    intro p q hp hq h₁ h₂ E hE G hG
    have c₁ := circleSet_eq_of_range h₁
    have c₂ := circleSet_eq_of_range h₂
    refine hG.of_isPointedDiffeomorphism (P := withCircles hp.lower hp.upper hp.crosses)
      (Q := withCircles hq.lower hq.upper hq.crosses)
      (Diffeomorph.refl 𝓘(ℝ, ℂ) C.Closed ∞) hp.admissible hq.admissible
      ⟨((cappedDiagram C hs).isPointedDiffeomorphism_refl).1, ?_, ?_, by simp⟩
      (isClassClosed_pairIn hfield hp) (isClassClosed_pairIn hfield hq)
      (fun x y hxy => ?_) (fun χ F ε => ?_) (fun χ => isTotalOn_pairRule hq hE χ _)
      (fun χ => exists_isTwist_pairRule hp (hE.congr c₁.symm c₂.symm) χ _)
    · exact h₁
    · exact h₂
    · have hxy : y.1 = x.1 := SymmetricProductSpace.ext (hxy.trans (Multiset.map_id _))
      exact ⟨fun h E hE r hr => h E (hE.congr c₁.symm c₂.symm) r (hr.trans hxy),
        fun h E hE r hr => h E (hE.congr c₁ c₂) r (hr.trans hxy.symm)⟩
    · have hoff : offCurves (range ∘ p.1) (range ∘ p.2) = offCurves (range ∘ q.1) (range ∘ q.2) :=
        congrArg₂ (fun A B => (A ∪ B)ᶜ) c₁ c₂
      exact exists_congr fun E => exists_congr fun P =>
        and_congr ⟨fun hE => hE.congr c₁ c₂, fun hE => hE.congr c₁.symm c₂.symm⟩
          (and_congr_right fun _ => by rw [hoff]; rfl)
  have c₁ := circleSet_eq_of_range h₁
  have c₂ := circleSet_eq_of_range h₂
  exact ⟨hp, hq, ⟨fun ⟨E, hE⟩ => ⟨E, hE.congr c₁ c₂⟩,
    fun ⟨E, hE⟩ => ⟨E, hE.congr c₁.symm c₂.symm⟩⟩, fun E hE =>
    ⟨key hp hq h₁ h₂ E (hE.congr c₁ c₂), key hq hp h₁.symm h₂.symm E hE⟩⟩

include hfield in
/-- **A capping whose two pairs are related** has the twisted groups of a capping around any compact
set of the old diagram that it holds. -/
theorem exists_capping_of_twistRelated [Nonempty D.Surface] [Nonempty D'.Surface] (h : 0 < D.size)
    (h' : 0 < D'.size) (hD' : D'.IsAdmissible)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface)
    (he : ∀ x, D'.inclusion (e x) = D.inclusion x)
    (hrange : range D'.inclusion = range D.inclusion) (hsz : D'.size = D.size)
    {K : Set D.Surface} (hK : IsCompact K) {L : Set D'.Surface} (C : D'.Capping L)
    (hsrc : e '' (K ∪ ⋃ i, range (D.lower i) ∪ range (D.upper i)) ⊆ C.map.source)
    (hrel : TwistRelatedIn O (carriedPair e hsz C h') (C.lower, C.upper)) :
    ∃ C₀ : D.Capping K,
      KeepsTwistedGroups (cappedCharRule C₀ h) (cappedIn O C₀ h) (cappedCharRule C h')
          (cappedIn O C h') ∧
        KeepsTwistedGroups (cappedCharRule C h') (cappedIn O C h') (cappedCharRule C₀ h)
          (cappedIn O C₀ h) := by
  obtain ⟨hp, hq, -, hrel⟩ := hrel
  have hKC : e '' K ⊆ C.map.source := (image_mono subset_union_left).trans hsrc
  have hcirc : ∀ i, range (e ∘ D.lower i) ∪ range (e ∘ D.upper i) ⊆ C.map.source := fun i => by
    rw [range_comp e, range_comp e, ← image_union]
    exact (image_mono (subset_union_of_subset_right
      (subset_iUnion (fun i => range (D.lower i) ∪ range (D.upper i)) i) K)).trans hsrc
  have hreal := isRealisedBy_carried e he hrange hsz C h' hcirc
  obtain ⟨C₀, b₁, b₂⟩ := exists_capping_twistedIn (O := O) hfield hp hreal h hK fun x hx =>
    ⟨e x, hKC (mem_image_of_mem e hx), he x⟩
  obtain ⟨r₁, r₂⟩ := hrel D hreal
  have hown : pairIn O hq = cappedIn O C h' := pairIn_own hfield C h' hD'
  have hrule : pairRule hq = cappedCharRule C h' := pairRule_own C h' hD'
  rw [hown, hrule] at r₁ r₂
  exact ⟨C₀, b₂.trans r₁, r₂.trans b₁⟩

end Field

/-- **An isotopy carries the twisted groups.** -/
theorem carriesTwistedGroups_of_isIsotopy (hγ : γ.IsBalanced)
    (hiso : BalancedDiagram.IsIsotopy D D') (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) :
    CarriesTwistedGroups O D D' := by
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
  exact exists_capping_of_twistRelated hfield h h' hD' e he hiso.2.1 hsz hK C hTC
    ((isInnerMoveRelation_twistRelatedIn O C h' hfield).of_isotopic
      (isInnerTranslateInvariant_twistRelatedIn hfield)
      (isInnerFingerInvariant_twistRelatedIn hfield)
      (isInnerTranslateInvariant_swapRel_twistRelatedIn hfield)
      (isInnerFingerInvariant_swapRel_twistRelatedIn hfield) hX hXp hwX hw hp hq ha hc)

/-- **A handleslide carries the twisted groups.** -/
theorem carriesTwistedGroups_of_isHandleslide (hγ : γ.IsBalanced)
    (hslide : BalancedDiagram.IsHandleslide D D') (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) :
    CarriesTwistedGroups O D D' := by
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
  refine exists_capping_of_twistRelated (O := O) hfield h h' hD' e he hslide.2.1 hsz hK C hTC ?_
  have hR := isInnerMoveRelation_twistRelatedIn O C h' hfield
  rcases hsl with ⟨hup, hlo⟩ | ⟨hlo, hup⟩
  · exact hR.of_lowerSlide (isInnerTranslateInvariant_twistRelatedIn hfield)
      (isInnerFingerInvariant_twistRelatedIn hfield)
      (isInnerTranslateInvariant_swapRel_twistRelatedIn hfield)
      (isInnerFingerInvariant_swapRel_twistRelatedIn hfield)
      (isInnerThinSlideInvariant_swapRel_twistRelatedIn hfield hl) hX hXp hwX hw hp hq hup hlo
  · exact hR.of_upperSlide (isInnerTranslateInvariant_twistRelatedIn hfield)
      (isInnerFingerInvariant_twistRelatedIn hfield)
      (isInnerTranslateInvariant_swapRel_twistRelatedIn hfield)
      (isInnerFingerInvariant_swapRel_twistRelatedIn hfield)
      (isInnerThinSlideInvariant_twistRelatedIn hfield hu) hX hXp hwX hw hp hq hlo hup

/-- **A move carries the twisted groups both ways.** -/
theorem carriesTwistedGroups_of_move (hγ : γ.IsBalanced)
    (h : BalancedDiagram.IsIsotopy D D' ∨ BalancedDiagram.IsHandleslide D D')
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) :
    CarriesTwistedGroups O D D' ∧ CarriesTwistedGroups O D' D := by
  rcases h with h | h
  · exact ⟨carriesTwistedGroups_of_isIsotopy hγ h hD hD',
      carriesTwistedGroups_of_isIsotopy hγ h.symm hD' hD⟩
  · exact ⟨carriesTwistedGroups_of_isHandleslide hγ h hD hD',
      carriesTwistedGroups_of_isHandleslide hγ h.symm hD' hD⟩

end FurtherNotions.SuturedTransfer

end
