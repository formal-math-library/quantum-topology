import Canon.Lemmas.FurtherTheory.InfinityCat.CofinalAnodyne
import Canon.Lemmas.FurtherTheory.Yoneda.Proofs.SmallReplacement
import Canon.Lemmas.FoundationalLemmas.Cofinal.Basic
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesPoints
import Canon.Lemmas.InfinityCat.RightFibrationSpheres
import Canon.Lemmas.FurtherNotions.MappingSpectrum.ClassifyingFunctor

/-!
# Fibrations extend along inner anodyne maps

A left fibration over a simplicial set `K` is a map from `K` to the universe of left fibrations,
which is an infinity-category.  So it is the restriction of a left fibration over any simplicial set
in which `K` sits by an inner anodyne map.  The same holds for right fibrations, by reversal.  So a
map to `K` is cofinal as soon as it is cofinal as a map to the larger simplicial set.

See more: Lurie, *Higher topos theory*, Corollary 3.3.2.8 and Corollary 4.1.1.10.

## Main results

* `InfinityFoundations.exists_isPullback_leftFibrations`
* `InfinityFoundations.exists_isPullback_isRightFibration`
* `InfinityFoundations.isCofinal_of_comp_innerAnodyne`
-/

universe u

open CategoryTheory Limits Simplicial SSet
open InfinityCat InfinityCat.LeftStraighten Family FoundationalLemmas.SigmaInfinity

namespace InfinityFoundations

variable {K K' X : SSet.{u}} {j : K ⟶ K'}

/-- A left family extends along an inner anodyne map. -/
theorem exists_pull_eq (hj : innerAnodyneExtensions j) {e : Family K} (he : e.IsLeft) :
    ∃ e' : Family K', e'.IsLeft ∧ e'.pull j = e := by
  have := exists_universe_equivalence.{u}.1
  let F : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ leftUniverse.{u} :=
    universeEquiv.symm ⟨e, (onSimplices_isLeft_iff e).2 he⟩
  have := FurtherTheory.innerAnodyneExtensions_ulift.{u + 1} hj _
    (mem_innerFibrations (terminal.from leftUniverse.{u}))
  have sq : CommSq F (SSet.uliftFunctor.{u + 1, u}.map j) (terminal.from leftUniverse.{u})
    (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  exact ⟨(universeEquiv sq.lift).1, (onSimplices_isLeft_iff _).1 (universeEquiv sq.lift).2,
    (universeEquiv_map j sq.lift).symm.trans <| congrArg Subtype.val <|
      (congrArg universeEquiv sq.fac_left).trans (universeEquiv.apply_symm_apply _)⟩

/-- **A left fibration is the restriction of one over any simplicial set in which its base sits by
an inner anodyne map.** -/
theorem exists_isPullback_leftFibrations (hj : innerAnodyneExtensions j) {p : X ⟶ K}
    (hp : leftFibrations p) :
    ∃ (X' : SSet.{u}) (p' : X' ⟶ K') (g : X ⟶ X'), leftFibrations p' ∧ IsPullback g p p' j := by
  obtain ⟨e', he', h⟩ := exists_pull_eq hj (isLeft_ofMap hp)
  have hg : ∃ g, IsPullback g (e'.pull j).proj e'.proj j :=
    ⟨_, FurtherNotions.MappingSpectrum.isPullback_pullMap e' j⟩
  rw [h] at hg
  obtain ⟨g, hg⟩ := hg
  exact ⟨e'.total, e'.proj, (ofMapIso p).inv ≫ g, he', hg.of_iso (ofMapIso p) (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (by simp) (by simp [ofMapIso_hom_comp]) (by simp) (by simp)⟩

/-- **A right fibration is the restriction of one over any simplicial set in which its base sits by
an inner anodyne map.** -/
theorem exists_isPullback_isRightFibration (hj : innerAnodyneExtensions j) {p : X ⟶ K}
    (hp : InfinityCat.IsRightFibration p) :
    ∃ (X' : SSet.{u}) (p' : X' ⟶ K') (g : X ⟶ X'), InfinityCat.IsRightFibration p' ∧
      IsPullback g p p' j := by
  obtain ⟨X', p', g, hp', sq⟩ := exists_isPullback_leftFibrations
    (FurtherTheory.innerAnodyneExtensions_op hj) hp.leftFibrations_opFunctor
  have : opFunctor.{u}.IsEquivalence := inferInstanceAs opEquivalence.{u}.functor.IsEquivalence
  let e := opFunctorCompOpFunctorIso.{u}
  have sq' := (sq.map opFunctor).of_iso (fst' := (e.app X).inv ≫ opFunctor.map g)
    (f' := opFunctor.map p' ≫ (e.app K').hom) (e.app X) (Iso.refl _) (e.app K) (e.app K')
    (by simp) (e.hom.naturality p) (by simp) (e.hom.naturality j)
  exact ⟨_, _, _, (isRightFibration_iff_rlp _).2 ((MorphismProperty.cancel_right_of_respectsIso _ _ _).2
    ((isRightFibration_iff_rlp _).1 (isRightFibration_op hp'))), sq'⟩

/-- An inner anodyne map is cofinal. -/
theorem isCofinal_of_innerAnodyne (hj : innerAnodyneExtensions j) : InfinityCat.IsCofinal j :=
  FurtherTheory.isCofinal_of_rightAnodyne fun _ _ q hq =>
    have := hq.innerFibration
    hj _ (mem_innerFibrations q)

/-- **A map is cofinal as soon as its composite with an inner anodyne map after it is.** -/
theorem isCofinal_of_comp_innerAnodyne {C : SSet.{u}} {f : C ⟶ K} (hj : innerAnodyneExtensions j)
    (h : InfinityCat.IsCofinal (f ≫ j)) : InfinityCat.IsCofinal f := by
  intro X q hq
  obtain ⟨X', q', g, hq', sq⟩ := exists_isPullback_isRightFibration hj hq
  have := FoundationalLemmas.Cofinal.kanComplex_mapOver hq' (𝟙 K')
  have := FoundationalLemmas.Cofinal.kanComplex_mapOver hq' j
  have := FoundationalLemmas.Cofinal.kanComplex_mapOver hq' (f ≫ j)
  have h₁ := (isCofinal_of_innerAnodyne hj X' q' hq').isWeakEquivalence
  have h₂ := (h X' q' hq').isWeakEquivalence
  rw [← mapOver.restrict_comp_precomp f j q'] at h₂
  refine (isHomotopyEquivalence_of_isWeakEquivalence (h₁.of_comp_left h₂)).of_arrow_iso
    (FoundationalLemmas.Cofinal.mapOverPullbackIso sq (𝟙 K) (Category.id_comp j)).symm
    (FoundationalLemmas.Cofinal.mapOverPullbackIso sq f rfl).symm ?_
  rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  ext n h
  exact Subtype.ext (Category.assoc _ _ _).symm

end InfinityFoundations
