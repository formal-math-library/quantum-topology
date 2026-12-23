import Canon.Lemmas.DerivedGeometry.QCohSigns
import Canon.Lemmas.InfinityCat.ConservativeHo
import Canon.Lemmas.InfinityCat.EquivalenceOfHomotopyCategory
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.LanglandsTheory.HalfTwist.SignedGerbe
import Canon.Lemmas.LanglandsTheory.Tori.InvolutionSplitting
import Canon.Lemmas.LanglandsStatement.HalfTwist.GerbeEquivalence
import Canon.Lemmas.LanglandsStatement.HalfTwist.RootDescent
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable

/-!
# Half-twisted D-modules for a trivialised line

Pullback along the section of its gerbe of square roots is an equivalence from the half-twisted
D-modules for a trivialised line to the D-modules on the prestack.  Pullback to the roots is
conservative, and each D-module on the roots is a summand of the pullback of its pushforward, on
which the automorphism `-1` of the gerbe acts by `-1`.

## Main results

* `LanglandsStatement.HalfTwist.isEquivalence_dmodPullback_rootedInclusion`: the D-modules on the
  gerbe are those on its rooted points;
* `LanglandsStatement.HalfTwist.isEquivalence_halfTwisted_sqrtSection`: **untwisting**.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat
open LanglandsSpectral (rootedGerbe rootBundle rootProj hasTrivialisingRoot_of_hom
  isEquivalence_inducedFunctor_rootSection)

namespace LanglandsStatement.HalfTwist

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {L : StackLine X}
  (e : StackLine.Iso (StackLine.trivial X) L)

/-- The rooted points in the gerbe. -/
abbrev rootedInclusion : (rootedGerbe e).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory :=
  restrictPointsι _ _ (hasTrivialisingRoot_of_hom e)

/-- **The gerbe has the D-modules of its rooted points**, as roots exist étale locally. -/
theorem isEquivalence_dmodPullback_rootedInclusion :
    InfinityCat.IsEquivalence (dmodPullback (rootedInclusion e)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  refine (MarkedPair.Descends.iff_isEquivalence hq.1
    (LanglandsTheory.baseAt_algebra_whiskerRight _)
    ((LanglandsTheory.baseAt_algebra_whiskerRight _).trans ?_)
    (Prestack.whiskerLeft_underlyingPullback_family _)).2 (LanglandsTheory.descends_restrictPointsι e)
  rw [← Category.assoc (Prestack.dgPointsMap _), Prestack.dgPointsMap_algebra]

/-- **The bundle of roots has the D-modules of the prestack.** -/
theorem isEquivalence_dmodPullback_rootSection :
    InfinityCat.IsEquivalence (dmodPullback (LanglandsSpectral.rootSection e)) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  exact isEquivalence_pullback_deRhamMap (LanglandsSpectral.rootSection e)
    fun R _ => isEquivalence_inducedFunctor_rootSection e R

/-- Pullback to the roots detects isomorphisms. -/
theorem isConservative_dmodPullback_rootProj : IsConservative (dmodPullback (rootProj e)) :=
  isConservative_dmodPullback_of_reached (rootProj e) fun P _ q => by
    obtain ⟨v⟩ := P.property
    have h : ((rootedGerbe e).p.map (𝟙 P)).hom.toRingHom = RingHom.id _ :=
      congrArg (fun f => f.hom.toRingHom) ((rootedGerbe e).p.map_id P)
    refine ⟨⟨P, v⟩, P, 𝟙 P, ⟨𝟙 P⟩, h ▸ ?_, h ▸ ⟨q, congrFun PrimeSpectrum.comap_id q⟩⟩
    exact RingHom.smooth_algebraMap.2 inferInstance

/-- Pullback to the rooted points takes the action of `-1` to the action of `-1`. -/
theorem hoPullback_rootedInclusion_involutionClass
    (N : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌) :
    (hoPullback (rootedInclusion e)).map (involutionClass L N) =
      rootedInvolution e ((dmodPullback (rootedInclusion e)).app _ N) :=
  (Truncated.mapHomotopyCategory_homMk _ _).trans
    (congrArg Truncated.HomotopyCategory.homMk (Truncated.Edge.ext
      (LanglandsSpectral.underlyingPullback_actEdge (rootedInclusion e) (rootedNeg e)
        (gerbeCentre L) (fun _ => rfl) N)))

/-- Pullback to the roots is an equivalence from the D-modules that `-1` negates. -/
theorem isEquivalence_negated_rootProj
    [Preadditive (hoFunctor.obj (Prestack.QCoh (rootedGerbe e).deRham : SSet.{u + 1}))]
    (P : ObjectProperty (hoFunctor.obj (Prestack.QCoh (rootedGerbe e).deRham : SSet.{u + 1})))
    (hP : ∀ b, P (SSet.hoObj b) ↔ rootedInvolution e b = -𝟙 _) :
    (P.ι ⋙ hoPullback (rootProj e)).IsEquivalence := by
  let Z := (rootedGerbe e).deRham
  have hZ := StableSheaves.isStableCategory_qcoh Z
  have hY := StableSheaves.isStableCategory_qcoh (rootBundle e).deRham
  have := hZ.quasicategory
  have := hY.quasicategory
  let _ := hoPreadditive hY
  have : IsIdempotentComplete (hoFunctor.obj (Prestack.QCoh Z : SSet.{u + 1})) :=
    isIdempotentComplete_of_stable.{u, u + 1} hZ (StableSheaves.exists_colimits_qcoh Z).1
  let S := hoPullback (rootProj e)
  have : S.Additive := additive_hoFunctor_map.{u} hZ hY
    (FurtherTheory.SheafColimits.isCocomplete_qcoh _)
    (FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback (deRhamMap (rootProj e)))
  have : S.ReflectsIsomorphisms :=
    (isConservative_dmodPullback_rootProj e).reflectsIsomorphisms_hoFunctor
  let c : CatCenter (hoFunctor.obj (Prestack.QCoh Z : SSet.{u + 1})) :=
    (rootedGerbe e).hoCentre (rootedNeg e)
  have hb : ∀ Y : hoFunctor.obj (Prestack.QCoh Z : SSet.{u + 1}), ∃ b, SSet.hoObj b = Y :=
    Truncated.HomotopyCategory.mk_surjective
  refine CategoryTheory.Functor.isEquivalence_ι_comp_of_involution (fun Y => c.app Y)
    (fun f => c.naturality f) (fun Y => ?_) (Prestack.isIso_id_add_id Z) (fun M => ?_) P fun Y => ?_
  · obtain ⟨b, rfl⟩ := hb Y
    exact rootedInvolution_comp_self e b
  · obtain ⟨b, ε, h⟩ := exists_terminalArrow_rootProj e M
    exact ⟨SSet.hoObj b, ε, h⟩
  · obtain ⟨b, rfl⟩ := hb Y
    exact hP b

/-- **Untwisting**: pullback along the section of a trivialised line is an equivalence from the
half-twisted D-modules to the D-modules on the prestack. -/
theorem isEquivalence_halfTwisted_sqrtSection :
    InfinityCat.IsEquivalence ((halfTwisted L).ι ≫ dmodPullback (sqrtSection e)) := by
  let Z := (squareRootGerbe L).deRham
  have hS := StableSheaves.isStableCategory_qcoh Z
  have hR := StableSheaves.isStableCategory_qcoh (rootedGerbe e).deRham
  have := hS.quasicategory
  have := hR.quasicategory
  have hQX := (StableSheaves.isStableCategory_qcoh X.deRham).quasicategory
  let _ := hoPreadditive hS
  let _ := hoPreadditive hR
  let E := hoPullback (rootedInclusion e)
  let r := LanglandsSpectral.rootSection e
  have : E.IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_dmodPullback_rootedInclusion e)
  have : (hoPullback r).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_dmodPullback_rootSection e)
  have : E.Additive := additive_hoFunctor_map.{u} hS hR
    (FurtherTheory.SheafColimits.isCocomplete_qcoh _)
    (FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback _)
  have hQ : Quasicategory (halfTwisted L : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fullSubcomplex _
  let I := (hoFunctor.map (halfTwisted L).ι).toFunctor
  have : I.Full := full_mapHomotopyCategory_ι _
  have : I.Faithful := faithful_mapHomotopyCategory_ι _
  let c : CatCenter (hoFunctor.obj (Prestack.QCoh (rootedGerbe e).deRham : SSet.{u + 1})) :=
    (rootedGerbe e).hoCentre (rootedNeg e)
  let P : ObjectProperty (hoFunctor.obj (Prestack.QCoh (rootedGerbe e).deRham : SSet.{u + 1})) :=
    fun Y => c.app Y = -𝟙 Y
  have hP := isEquivalence_negated_rootProj e P fun _ => Iff.rfl
  have hF (F : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌) :
      F ∈ (halfTwisted L).obj (op ⦋0⦌) ↔ P (E.obj (SSet.hoObj F)) := by
    refine (mem_halfTwisted_iff_involution L F).trans ((E.map_injective.eq_iff
      (a := involutionClass L F) (b := -𝟙 _)).symm.trans ?_)
    rw [E.map_neg, E.map_id]
    exact Eq.congr_left (hoPullback_rootedInclusion_involutionClass e F)
  have hb (Y : hoFunctor.obj (Prestack.QCoh Z : SSet.{u + 1})) : ∃ F, SSet.hoObj F = Y :=
    Truncated.HomotopyCategory.mk_surjective Y
  have hI : ∀ a, P ((I ⋙ E).obj a) := fun a => by
    obtain ⟨⟨⟨F, hF'⟩⟩⟩ := a
    exact (hF F).1 hF'
  let J := P.lift (I ⋙ E) hI
  have : J.EssSurj := ⟨fun ⟨Y, hY⟩ => by
    obtain ⟨F, ⟨i⟩⟩ : ∃ F, Nonempty (E.obj (SSet.hoObj F) ≅ Y) := by
      obtain ⟨F, h⟩ := hb (E.objPreimage Y)
      exact ⟨F, ⟨eqToIso (congrArg E.obj h) ≪≫ E.objObjPreimageIso Y⟩⟩
    have h : F ∈ (halfTwisted L).obj (op ⦋0⦌) := (hF F).2 <| by
      have hi : i.hom ≫ c.app Y = c.app _ ≫ i.hom := c.naturality i.hom
      change c.app _ = -𝟙 _
      rw [← cancel_mono i.hom, ← hi, hY, Preadditive.comp_neg, Preadditive.neg_comp,
        Category.comp_id, Category.id_comp]
    exact ⟨Truncated.HomotopyCategory.mk (V := (truncation 2).obj (halfTwisted L : SSet.{u + 1}))
      ⟨F, h⟩, ⟨P.fullyFaithfulι.preimageIso i⟩⟩⟩
  have : J.Full := inferInstance
  have : J.Faithful := inferInstance
  have hJ : J.IsEquivalence := { }
  have hIS : (hoFunctor.map ((halfTwisted L).ι ≫ dmodPullback (sqrtSection e))).toFunctor =
      J ⋙ (P.ι ⋙ hoPullback (rootProj e)) ⋙ hoPullback r := by
    have h₁ : hoPullback (sqrtSection e) = (E ⋙ hoPullback (rootProj e)) ⋙ hoPullback r :=
      (hoPullback_comp r ((rootProj e).comp (rootedInclusion e)) rfl).symm.trans
        (congrArg (· ⋙ hoPullback r) (hoPullback_comp (rootProj e) (rootedInclusion e) rfl).symm)
    exact (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).trans (congrArg (I ⋙ ·) h₁)
  have hSc := FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback
    (deRhamMap (sqrtSection e))
  refine isEquivalence_of_homotopyCategory (C := ⟨_, hQ⟩) (D := ⟨_, hQX⟩)
    (ObjectProperty.homMk ((halfTwisted L).ι ≫ dmodPullback (sqrtSection e)))
    (fun n => hasColimitsOfShape_of_isCocomplete (isCocomplete_halfTwisted L)
      fun _ => inferInstance) (fun n h x hx => ?_) ?_
  · exact (Category.assoc h _ _).symm ▸ (preservesSmallColimits_iff _).1 hSc _
      (fun _ => inferInstance) _ _
      ((preservesSmallColimits_iff _).1 (preservesSmallColimits_halfTwisted_ι L) _
        (fun _ => inferInstance) h x hx)
  · exact (congrArg CategoryTheory.Functor.IsEquivalence hIS).mpr inferInstance

end LanglandsStatement.HalfTwist

end
