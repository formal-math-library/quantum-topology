import Canon.Bridge.Proofs.InfinityCat.Filtered.SpacesPointCompact
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.CompactArrows
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SpacesUniversal
import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Comparison
import Canon.Lemmas.LanglandsSpectral.SL.AtlasAccessible

/-!
# Filtered colimits of spaces and left fibrations

The colimit of a diagram of spaces is the homotopy type of the left fibration that it classifies.
So a cocone on a small filtered diagram of spaces is a colimit exactly when, in the left fibration
classified by the cocone, the points over the diagram are weakly equivalent to all the points.

See more: Lurie, *Higher topos theory*, Corollary 3.3.4.6.

## Main results

* `InfinityCat.isColimitCocone_of_isWeakEquivalence_start`: the criterion on a weakly contractible
  diagram.
* `InfinityCat.isColimitCocone_spaces_iff`: the comparison on a small filtered diagram.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open SSet.mapCollage (IsSource inclBase proj)
open InfinityFoundations (pointedSpacesProjection)

noncomputable section

namespace InfinityCat

/-- Multiplying the diagram with the point does not change whether the points over the diagram are
weakly equivalent to those over the cocone. -/
theorem isWeakEquivalence_start_point_iff {K S Y : SSet.{u}} (p : Y ⟶ S) (h : K ⊗ Δ[1] ⟶ S) :
    HigherCat.IsWeakEquivalence
        (pullback.fst (pullback.snd p (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀) ↔
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p h) ι₀) := by
  let s := snd (Δ[0] : SSet.{u}) K
  have : IsIso s := ⟨lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K),
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [s]),
    lift_snd _ _⟩
  let r := pullback.map p (s ▷ Δ[1] ≫ h) p h (𝟙 Y) (s ▷ Δ[1]) (𝟙 S) (by simp) (by simp)
  have : IsIso r := pullback.map_isIso _ _ _ _ _ _ _ _ _
  let m := pullback.map (pullback.snd p (s ▷ Δ[1] ≫ h)) ι₀ (pullback.snd p h) ι₀ r s (s ▷ Δ[1])
    (pullback.lift_snd _ _ _).symm (SSet.ι₀_comp _)
  have : IsIso m := pullback.map_isIso _ _ _ _ _ _ _ _ _
  have e : m ≫ pullback.fst (pullback.snd p h) ι₀ = pullback.fst _ _ ≫ r := pullback.lift_fst _ _ _
  refine ⟨fun hw => (HigherCat.isWeakEquivalence_of_isIso m).of_comp_left ?_, fun hw =>
    (HigherCat.isWeakEquivalence_of_isIso r).of_comp_right ?_⟩
  · rw [e]
    exact hw.comp (HigherCat.isWeakEquivalence_of_isIso r)
  · rw [← e]
    exact (HigherCat.isWeakEquivalence_of_isIso m).comp hw

/-- The arrows from a value of `j` into a diagram are weakly equivalent to those into a cocone when,
in the slice under this value, the points over the diagram are weakly equivalent to all the points
over the cocone. -/
theorem isWeakEquivalence_vertexFibreMap_of_start {C P K : SSet.{u}} [Quasicategory P] (j : C ⟶ P)
    {k : K ⊗ Δ[1] ⟶ P} {x : P _⦋0⦌} (hk : ι₁ ≫ k = SSet.const x)
    (hK : HigherCat.IsWeakEquivalence (toUnit K)) (k₀ : K _⦋0⦌) (c : C _⦋0⦌)
    (hw : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd
      (altSlice.forget (SSet.const (j.app _ c) : (Δ[0] : SSet.{u}) ⟶ P)) k) ι₀)) :
    Canon.IsWeakEquivalence (vertexFibreMap
      (arrowsInto.reindex (j := j) (t := cone.desc k x hk) (cone.base K) rfl)
      (arrowsInto.reindex_src _ _) (SSet.const c)) := by
  let π := altSlice.forget (SSet.const (j.app _ c) : (Δ[0] : SSet.{u}) ⟶ P)
  let t := cone.desc k x hk
  have hbody : cone.body K ≫ t = k := cone.body_desc _ _ _
  have hq : leftFibrations (pullback.snd π t) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback π t)
      (altSlice.leftFibrations_forget _)
  have hb := cone.isWeakEquivalence_base hq hK k₀ <| by
    refine (isWeakEquivalence_fst_iff_of_isPullback ((IsPullback.of_hasPullback
      (pullback.snd π t) (cone.body K)).paste_horiz (IsPullback.of_hasPullback π t)) ι₀).2 ?_
    rw [hbody]
    exact hw
  obtain ⟨g, -, sq⟩ := exists_isPullback_vertexFibre_src (j := j) t c
  have sq' := arrowsInto.isPullback_vertexFibreMap j t (cone.base K) c
  rw [HigherCat.Bridge.isWeakEquivalence_iff, ← sq'.isoPullback_hom_fst]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_fst_iff_of_isPullback sq (cone.base K)).2 hb)

/-- **A cocone of spaces whose points come from the diagram is a colimit.** -/
theorem isColimitCocone_of_isWeakEquivalence_start {K : SSet.{u + 1}}
    (hK : HigherCat.IsWeakEquivalence (toUnit K)) (k₀ : K _⦋0⦌)
    {h : K ⊗ Δ[1] ⟶ kanComplexNerve.{u}} {a : kanComplexNerve.{u} _⦋0⦌}
    (ha : ι₁ ≫ h = SSet.const a)
    (hw : HigherCat.IsWeakEquivalence
      (pullback.fst (pullback.snd pointedSpacesProjection.{u} h) ι₀)) :
    IsColimitCocone h a := by
  have := kanComplexNerve_isQuasicategory.{u}
  have := HomInitial.quasicategory_point.{u + 1}
  have hcyl (z : kanComplexNerve.{u} _⦋0⦌) := KanExtensions.isColimitCylinder_cyl_comp_inclBase
    isFullyFaithful_point (proj pointMap.{u}) isExtendedAt_proj_point z
  refine isColimitCocone_iff_isColimitCylinder.2 ?_
  refine (isColimitCylinder_comp_iff_of_pointwise pointMap.{u} (𝟙 _) ha (fun v => hcyl _)
    fun c => ?_).2 (hcyl a)
  obtain ⟨c, rfl⟩ : ∃ c₀, c = SSet.const c₀ :=
    ⟨SSet.yonedaEquiv c, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  refine isWeakEquivalence_vertexFibreMap_of_start _ _ hK k₀ c ?_
  rw [show pointMap.{u}.app _ c = kanComplexNerve.point.{u} from const_app_vertex _ _]
  exact hw

/-- **Filtered colimits of spaces and left fibrations.** A cocone on a small filtered diagram of
spaces is a colimit exactly when the points over the diagram are weakly equivalent to those over
the cocone. -/
theorem isColimitCocone_spaces_iff {K : SSet.{u + 1}} [∀ n, Small.{u} (K.obj n)]
    (hK : SSet.IsCardinalFiltered.{u} Cardinal.aleph0 K) {h : K ⊗ Δ[1] ⟶ kanComplexNerve.{u}}
    {a : kanComplexNerve.{u} _⦋0⦌} (ha : ι₁ ≫ h = SSet.const a) :
    IsColimitCocone h a ↔ HigherCat.IsWeakEquivalence
      (pullback.fst (pullback.snd pointedSpacesProjection.{u} h) ι₀) := by
  have := kanComplexNerve_isQuasicategory.{u}
  refine ⟨fun hh => (isWeakEquivalence_start_point_iff _ h).1 ?_, fun hw => ?_⟩
  · obtain ⟨s, hs, hsp⟩ : ∃ s, InfinityCat.IsStronglyInitial s ∧
        pointedSpacesProjection.{u}.app _ s = kanComplexNerve.point.{u} :=
      ⟨_, HomInitial.isStronglyInitial_identity _, SSet.yonedaEquiv_const _⟩
    exact LanglandsSpectral.isWeakEquivalence_start_of_isCardinalCompact hK hh
      (altSlice.leftFibrations_forget _) hs (hsp.symm ▸ isCardinalCompact_point le_rfl)
  · obtain ⟨k₀⟩ := hK.nonempty_vertex le_rfl
    refine isColimitCocone_of_isWeakEquivalence_start ?_ k₀ ha hw
    have h := CobordismProgram.isWeakEquivalence_of_sSet
      (isContractible_of_finite_nullhomotopic (hK.exists_homotopy_const le_rfl))
    rw [toUnit_unique (toUnit K) (stdSimplex.isTerminalObj₀.from K ≫ toUnit _)]
    exact h.comp Eventual.isWeakEquivalence_toUnit_point

end InfinityCat

end
