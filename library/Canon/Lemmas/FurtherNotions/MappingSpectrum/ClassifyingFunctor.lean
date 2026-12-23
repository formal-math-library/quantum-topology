import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesPoints
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.UniverseClassify
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.LeftClasses.Basic
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration
import Canon.Lemmas.InfinityCat.PathFibreProduct.SliceBase
import Canon.Lemmas.InfinityCat.PullbackNaturalEquivalence
import Canon.Lemmas.InfinityCat.StronglyInitialEquivalence
import Canon.Lemmas.SatakeTheory.IndCompletion.ClassifiedFibration

/-!
# Functors to spaces classify left fibrations

Every left fibration with small fibres over an infinity-category is classified by a functor to
spaces.  The universe of left families is equivalent to spaces, and its tautological family to the
universal left fibration; a left fibration with small fibres is the restriction of the tautological
family along the map that labels its fibres.

See more: Lurie, *Higher topos theory*, Corollary 3.3.2.8.

## Main results

* `FurtherNotions.MappingSpectrum.classifyLabelledIso`: a left family with small labels as a
  restriction of the tautological one.
* `FurtherNotions.MappingSpectrum.exists_isClassifiedBySpaces`: classifying functors exist.
-/

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
open InfinityCat InfinityCat.LeftStraighten Family InfinityFoundations
open FoundationalLemmas.SigmaInfinity SatakeTheory.ClassifiedFibration

noncomputable section

namespace FurtherNotions.MappingSpectrum

/-- Under an equivalence from the universe of left families to spaces that carries the family with
a single member to the point, the tautological family is the universal left fibration. -/
theorem exists_isEquivalenceOver_spaceFamily [Quasicategory leftUniverse.{w}]
    {Φ : leftUniverse.{w} ⟶ kanComplexNerve.{w}} (hΦ : InfinityCat.IsEquivalence Φ)
    {E : Family (Δ[0] : SSet.{w})} {hE : E.IsLeft} (hP : IsPointFamily E)
    (hv : VertexIso kanComplexNerve.{w} (Φ.app _ (universeVertex E hE))
      kanComplexNerve.point.{w}) :
    ∃ e, IsEquivalenceOver spaceFamily.{w}.proj (classifiedFibration.proj Φ) e := by
  have : Quasicategory kanComplexNerve.{w} := SSet.kanComplexNerve_isQuasicategory
  have : Quasicategory (universeOf.{w} (fun _ e => e.IsLeft) IsLeft.property) :=
    inferInstanceAs (Quasicategory leftUniverse.{w})
  obtain ⟨t, ht, htE⟩ := exists_isStronglyInitial_of_isPointFamily (hE := hE) hP
  refine (exists_isEquivalenceOver_iff leftFibrations_universalFamily
    (leftFibrations_proj Φ) ht).2 ?_
  obtain ⟨i⟩ := hv
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i.symm
  obtain ⟨hb, hb'⟩ := isStronglyInitial_id kanComplexNerve.point.{w}
  have hτ := altSlice.leftFibrations_forget
    (SSet.const kanComplexNerve.point.{w} : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w})
  obtain ⟨z, hz, e', he'⟩ := LeftClass.exists_edge_from hτ hb e
  have hz' : IsStronglyInitial z := hb'.of_invertible_forget e' <| by
    rw [isInvertibleEdge_iff_edge] at he ⊢
    exact (congrArg kanComplexNerve.{w}.IsInvertibleEdge he').mpr he
  have hc : (SSet.const (universeVertex E hE) : Δ[0] ⟶ leftUniverse.{w}) ≫ Φ =
      (SSet.const z : Δ[0] ⟶ _) ≫ pointedSpacesProjection := by
    rw [SSet.const_comp, SSet.const_comp]
    exact congrArg _ hz.symm
  let l : (classifiedFibration Φ) _⦋0⦌ := SSet.yonedaEquiv (pullback.lift _ _ hc)
  refine ⟨l, ?_, ?_⟩
  · refine Eq.trans ?_ htE.symm
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ hc)).trans (SSet.yonedaEquiv_const _))
  · obtain ⟨-, -, G, -, hG⟩ := id hΦ
    refine ((SSet.leftFibrations.isCoCartesianFibration hτ).exists_isEquivalence_lift_of_isPullback
      (IsPullback.of_hasPullback Φ pointedSpacesProjection).flip hΦ
        hG.symm).1.isStronglyInitial_of_app ?_
    refine (congrArg IsStronglyInitial ?_).mpr hz'
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ hc)).trans (SSet.yonedaEquiv_const _))

section Labels

variable {T : SSet.{u + 1}} (e : Family.{u + 1} T) (P : SmallLabelling e)

/-- The simplex of the base at which a labelled family is read off. -/
theorem uliftStdSimplexIso_hom_symm_tautSimplex {d : SimplexCategoryᵒᵖ} (t : T.obj d) :
    ((uliftStdSimplexIso d.unop).hom ≫ SSet.yonedaEquiv.symm t).app d ⟨tautSimplex d⟩ = t :=
  Functor.map_id_apply T d t

/-- The label of a member over a simplex equal to the given one. -/
def labelAt {d : SimplexCategoryᵒᵖ} {t b : T.obj d} (h : t = b) :
    e.Fibre t ≃ ULift.{u + 1} (P d b).1 :=
  (Equiv.ofBijective _ (e.transport_bijective h)).trans ((P d b).2.symm.trans Equiv.ulift.symm)

/-- The operations on labels. -/
theorem labelAt_act_heq {d d' : SimplexCategoryᵒᵖ} {t b : T.obj d} {t' b' c : T.obj d'}
    (h : t = b) (h' : t' = b') (θ : d ⟶ d') (hθ : T.map θ t = t') (hb : T.map θ b = c)
    (v : e.Fibre t) :
    HEq (labelAt e P h' (e.act θ hθ v)).down
      ((P d' c).2.symm (e.act θ hb ((P d b).2 (labelAt e P h v).down))) := by
  subst h hθ hb h'
  refine heq_of_eq (congrArg (P d' _).2.symm ?_)
  refine (e.transport_self rfl _).trans (congrArg (e.act θ rfl) ?_)
  exact ((e.transport_self rfl v).symm).trans ((P d _).2.apply_symm_apply _).symm

/-- **A left family with small labels is the restriction of the tautological family along its
classifying map.** -/
def classifyLabelledIso (he : e.IsLeft) :
    Family.Iso e (spaceFamily.{u}.pull (classifyLabelled e P he)) where
  equiv {d} t := labelAt e P (uliftStdSimplexIso_hom_symm_tautSimplex t).symm
  equiv_act {d d' t t'} θ h v := by
    refine ULift.ext _ _ (eq_of_heq (HEq.trans ?_ (cast_heq _ _).symm))
    refine labelAt_act_heq e P (uliftStdSimplexIso_hom_symm_tautSimplex t).symm
      (uliftStdSimplexIso_hom_symm_tautSimplex t').symm θ h ?_ v

end Labels

/-- The total object of a restricted family is a fibre product. -/
theorem isPullback_pullMap {B B' : SSet.{u}} (e : Family B) (f : B' ⟶ B) :
    IsPullback (e.pullMap f) (e.pull f).proj e.proj f where
  w := e.pullMap_proj f
  isLimit' := ⟨PullbackCone.IsLimit.mk _ (fun s => e.pullLift f s.snd s.fst s.condition)
    (fun _ => e.pullLift_pullMap _ _ _ _) (fun _ => e.pullLift_proj _ _ _ _)
    fun _ _ h₁ h₂ => e.pull_hom_ext f (h₂.trans (e.pullLift_proj _ _ _ _).symm)
      (h₁.trans (e.pullLift_pullMap _ _ _ _).symm)⟩

/-- The left fibration classified by a composite is a base change. -/
theorem isPullback_classifiedFibration_baseChange {B B' : SSet.{w + 1}} (G : B' ⟶ B)
    (F : B ⟶ kanComplexNerve.{w}) :
    IsPullback (classifiedFibration.baseChange G F) (classifiedFibration.proj (G ≫ F))
      (classifiedFibration.proj F) G := by
  refine IsPullback.of_right (h₁₂ := pullback.snd F pointedSpacesProjection)
    (v₁₃ := pointedSpacesProjection) (h₂₂ := F) ?_ ?_ (IsPullback.of_hasPullback F _).flip
  · have h : classifiedFibration.baseChange G F ≫ pullback.snd F pointedSpacesProjection =
        pullback.snd (G ≫ F) pointedSpacesProjection :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    exact (congrArg (fun a => IsPullback a _ _ _) h).mpr (IsPullback.of_hasPullback (G ≫ F) _).flip
  · exact pullback.lift_fst _ _ _

/-- A functor that classifies a left fibration classifies its base changes. -/
theorem isClassifiedBySpaces_comp {B B' X X' : SSet.{w + 1}} {p : X ⟶ B}
    {F : B ⟶ kanComplexNerve.{w}} (hF : IsClassifiedBySpaces p F) {g : B' ⟶ B} {i : X' ⟶ X}
    {t : X' ⟶ B'} (h : IsPullback i t p g) : IsClassifiedBySpaces t (g ≫ F) := by
  obtain ⟨hp, χ, hχ⟩ := hF
  obtain ⟨e, -, he⟩ := hχ.exists_baseChange (leftFibrations.isCoCartesianFibration hp)
    (leftFibrations.isCoCartesianFibration (leftFibrations_proj F)) h
    (isPullback_classifiedFibration_baseChange g F)
  exact ⟨MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) h hp, e, he⟩

/-- Naturally equivalent functors to spaces classify equivalent left fibrations. -/
theorem exists_isEquivalenceOver_proj {B : SSet.{w + 1}} [Quasicategory B]
    {F G : B ⟶ kanComplexNerve.{w}} (h : AreNaturallyEquivalent F G) :
    ∃ e, IsEquivalenceOver (classifiedFibration.proj F) (classifiedFibration.proj G) e := by
  have : Quasicategory kanComplexNerve.{w} := SSet.kanComplexNerve_isQuasicategory
  obtain ⟨e, he, -⟩ := (leftFibrations.isCoCartesianFibration (altSlice.leftFibrations_forget
    (SSet.const kanComplexNerve.point.{w} : (Δ[0] : SSet.{w + 1}) ⟶
      kanComplexNerve.{w}))).exists_isEquivalenceOver_of_areNaturallyEquivalent h
    (IsPullback.of_hasPullback F pointedSpacesProjection).flip
    (IsPullback.of_hasPullback G pointedSpacesProjection).flip
  exact ⟨e, he⟩

/-- A functor that is naturally equivalent to one classifying a left fibration classifies it. -/
theorem isClassifiedBySpaces_of_areNaturallyEquivalent {B X : SSet.{w + 1}} [Quasicategory B]
    {p : X ⟶ B} {F G : B ⟶ kanComplexNerve.{w}} (hF : IsClassifiedBySpaces p F)
    (h : AreNaturallyEquivalent F G) : IsClassifiedBySpaces p G := by
  obtain ⟨hp, χ, hχ⟩ := hF
  obtain ⟨e, he⟩ := exists_isEquivalenceOver_proj h
  exact ⟨hp, _, hχ.comp he (leftFibrations.isCoCartesianFibration hp)⟩

/-- **Every left fibration with small fibres over an infinity-category is classified by a functor
to spaces.** -/
theorem exists_isClassifiedBySpaces {X T : SSet.{w + 1}} [Quasicategory T] {p : X ⟶ T}
    (hp : leftFibrations p)
    (hs : ∀ (d : SimplexCategoryᵒᵖ) (t : T.obj d), Small.{w} {x : X.obj d // p.app d x = t}) :
    ∃ F : T ⟶ kanComplexNerve.{w}, IsClassifiedBySpaces p F := by
  obtain ⟨hU, Φ, E, hE, hΦ, hP, hv⟩ := exists_universe_equivalence.{w}
  obtain ⟨a, ha⟩ := exists_isEquivalenceOver_spaceFamily (hE := hE) hΦ hP hv
  let e : Family T := ofMap p
  have he : e.IsLeft := isLeft_ofMap hp
  let P : SmallLabelling e := fun d t =>
    haveI : Small.{w} (e.Fibre t) := hs d t
    ⟨Shrink.{w} (e.Fibre t), (equivShrink _).symm⟩
  let F₀ := classifyLabelled e P he
  have hU' : spaceFamily.{w}.IsLeft := leftFibrations_universalFamily
  obtain ⟨b, -, hb⟩ := ha.exists_baseChange (leftFibrations.isCoCartesianFibration hU')
    (leftFibrations.isCoCartesianFibration (leftFibrations_proj Φ))
    (isPullback_pullMap spaceFamily.{w} F₀) (isPullback_classifiedFibration_baseChange F₀ Φ)
  have hF : leftFibrations (classifiedFibration.proj (F₀ ≫ Φ)) := leftFibrations_proj _
  let i : Over.mk p ≅ Over.mk (spaceFamily.{w}.pull F₀).proj :=
    Over.isoMk ((ofMapIso p).symm ≪≫ (classifyLabelledIso e P he).totalIso)
      (((ofMapIso p).inv_comp_eq).2 (ofMapIso_hom_comp p).symm)
  refine ⟨F₀ ≫ Φ, hp, i.hom.left ≫ b, ?_⟩
  exact (isEquivalenceOver_of_overIso (X := Over.mk p) (Y := Over.mk (spaceFamily.{w}.pull F₀).proj)
    hp (hU'.pull F₀) i).trans hp hF hb

end FurtherNotions.MappingSpectrum
