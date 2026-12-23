import Canon.Bridge.Proofs.InfinityCat.Dualisable.MappingSpaceExact
import Canon.Bridge.Proofs.InfinityCat.EssentiallySmallFull
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DetectingCriterion
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SpacesUniversal
import Canon.Bridge.Proofs.InfinityCat.Presheaves.LocallySmallYoneda
import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.SpectraStable
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpectraLimits
import Canon.Lemmas.FurtherNotions.MappingSpectrum.Proofs.Classified

/-!
# Relative inner Homs are exact

A limit cone is detected by the spaces of maps into it, so a functor is left exact as soon as its
composites with the spaces of maps out of the objects of its target are.  Hence a relative inner
Hom of stable infinity-categories is exact in each variable when the action is exact in the second;
in particular the mapping spectra of an action of spectra that preserves colimits are.

See more: Gaitsgory–Rozenblyum, Chapter 1, Section 3.6.1; Lurie, *Higher topos theory*,
Proposition 5.1.3.2.

## Main results

* `FurtherNotions.isLeftExact_of_forall_evalAt`: left exactness is detected by spaces of maps.
* `FurtherNotions.IsRelativeInnerHom.isRightExact`: relative inner Homs are exact in each variable.
* `FurtherNotions.isRightExact_of_isRelativeInnerHom`: the case of actions of spectra.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet

noncomputable section

namespace FurtherNotions

open InfinityFoundations InfinityCat

section LeftExact

variable {X Y Z : SSet.{u}} [Quasicategory X] [Quasicategory Y] [Quasicategory Z]

/-- An equivalence keeps and reflects limit cones. -/
theorem isFinalCone_comp_iff_of_isEquivalence {F : X ⟶ Y} (hF : IsEquivalence F) {K : SSet.{u}}
    {h : K ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌} (hx : ι₀ ≫ h = SSet.const x) :
    IsFinalCone (h ≫ F) (F.app _ x) ↔ IsFinalCone h x := by
  rw [isFinalCone_iff_opCylinder hx, isFinalCone_iff_opCylinder
    (by rw [reassoc_of% hx, SSet.const_comp]), Functor.map_comp, ← Category.assoc]
  refine hF.op.isColimitCocone_comp_iff ?_
  rw [reassoc_of% InfinityCat.ι₁_opCylinder, ← Functor.map_comp, hx]
  rfl

/-- Left exactness is invariant under natural equivalence. -/
theorem isLeftExact_of_areNaturallyEquivalent {F G : X ⟶ Y} (h : AreNaturallyEquivalent F G)
    (hG : SSet.IsLeftExact G) : SSet.IsLeftExact F := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  exact (isRightExact_iff_isColimitCocone _).2 fun K _ c x hc =>
    (IsColimitCocone.comp_iff_of_areNaturallyEquivalent h.op hc.1).1
      ((isRightExact_iff_isColimitCocone _).1 hG K c x hc)

/-- Left exact maps compose. -/
theorem isLeftExact_comp {F : X ⟶ Y} {G : Y ⟶ Z} (hF : SSet.IsLeftExact F)
    (hG : SSet.IsLeftExact G) : SSet.IsLeftExact (F ≫ G) := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory Z.op := SSet.JoyalHorn.quasicategory_op
  rw [SSet.IsLeftExact, Functor.map_comp]
  exact isRightExact_comp hF hG

/-- The opposite of a right exact map is left exact. -/
theorem isLeftExact_op {F : X ⟶ Y} (hF : SSet.IsRightExact F) :
    SSet.IsLeftExact (opFunctor.map F) := by
  have hi : ∀ {A B : SSet.{u}} (f : A ⟶ B) [IsIso f], SSet.IsRightExact f :=
    fun f _ _ _ _ _ hc => mapsToColimit_of_isIso f hc
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory X.op.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory Y.op.op := SSet.JoyalHorn.quasicategory_op
  rw [SSet.IsLeftExact, LeftExactCone.opFunctor_map_opFunctor_map]
  exact isRightExact_comp (hi _) (isRightExact_comp hF (hi _))

omit [Quasicategory X] [Quasicategory Y] in
/-- A left exact map of stable infinity-categories is right exact. -/
theorem isRightExact_of_isLeftExact (hX : IsStableCategory X) (hY : IsStableCategory Y)
    {F : X ⟶ Y} (hF : SSet.IsLeftExact F) : SSet.IsRightExact F := by
  have := hX.quasicategory
  have := hY.quasicategory
  exact isRightExact_of_map_pullbackSquares hX hY F
    (fun z hz => isStronglyInitial_of_isHomInitial
      (isZeroVertex_of_isHomTerminal hY (isHomTerminal_app_of_isLeftExact hF hz.2)).1)
    (isPullbackSquare_comp_of_isLeftExact hF)

end LeftExact

section Detection

variable {U X : SSet.{w + 1}} [Quasicategory U] {j : U ⟶ presheaves.{w} U}

/-- **Limit cones are detected by the spaces of maps into them.** -/
theorem isFinalCone_of_forall_evalAt (hU : HasSmallSimplices.{w} U) (hj : IsYonedaEmbedding j)
    {K : SSet.{w + 1}} {h : K ⊗ Δ[1] ⟶ U} {x : U _⦋0⦌} (hx : ι₀ ≫ h = SSet.const x)
    (hh : ∀ u : U.op _⦋0⦌, IsFinalCone (h ≫ j ≫ evalAt kanComplexNerve.{w} u)
      ((j ≫ evalAt kanComplexNerve.{w} u).app _ x)) : IsFinalCone h x := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory U.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨g, hg, hge⟩ := exists_isEquivalence_lift (isFullyFaithful_of_isYonedaEmbedding hj
    (fun x F => hU.op.hasColimitsAlong_point x F)
    fun k z θ hθ hw => isColimitCylinder_of_isWeakEquivalence_points _ _ θ hθ hw)
  have := hge.2.1
  rw [← isFinalCone_comp_iff_of_isEquivalence hge hx]
  refine IsFinalCone.of_isFullInclusion (isFullInclusion_infinityCat_fullSubcomplex _) ?_
  rw [Category.assoc, hg, ← NatTrans.comp_app_apply, hg]
  refine isFinalCone_of_evalAt fun u => ?_
  rw [Category.assoc]
  exact hh u

/-- **A functor is left exact when the spaces of maps into its values are.** -/
theorem isLeftExact_of_forall_evalAt [Quasicategory X] (hU : HasSmallSimplices.{w} U)
    (hj : IsYonedaEmbedding j) {F : X ⟶ U}
    (hF : ∀ u : U.op _⦋0⦌, SSet.IsLeftExact (F ≫ j ≫ evalAt kanComplexNerve.{w} u)) :
    SSet.IsLeftExact F := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  refine (isLeftExact_iff_forall_mapsToLimit F).2 fun K _ p c hc => ?_
  rw [mapsToLimit_iff_isLimitCone_coneSpaceMap, isLimitCone_iff_isFinalCone,
    coneCylinder_coneSpaceMap, coneApex_coneSpaceMap]
  refine isFinalCone_of_forall_evalAt hU hj ?_ fun u => ?_
  · rw [reassoc_of% ι₀_coneCylinder, SSet.const_comp]
  have h := (isLeftExact_iff_forall_mapsToLimit _).1 (hF u) K p c hc
  rw [mapsToLimit_iff_isLimitCone_coneSpaceMap, isLimitCone_iff_isFinalCone,
    coneCylinder_coneSpaceMap, coneApex_coneSpaceMap] at h
  rwa [Category.assoc]

end Detection

/-- Few spectra have prescribed vertices. -/
theorem hasSmallSimplices_spectra : HasSmallSimplices.{w} spectra.{w} := by
  have : ∀ n, Small.{w} ((staircase.{w + 1} : SSet.{w + 1}).obj n) :=
    FoundationalLemmas.SigmaInfinity.small_staircase
  have h : HasSmallSimplices.{w} (pointedObjectCategory kanComplexNerve.{w} : SSet.{w + 1}) :=
    (hasSmallSimplices_kanComplexNerve.ihom Δ[1]).of_injective
      (pointedObjectCategory kanComplexNerve.{w}).ι fun _ => Subtype.val_injective
  exact (h.ihom (staircase.{w + 1} : SSet.{w + 1})).of_injective
    (spectra.objects (pointedObjectCategory kanComplexNerve.{w} : SSet.{w + 1})).ι
      fun _ => Subtype.val_injective

variable {U C D : SSet.{w + 1}} {a : U ⊗ C ⟶ D} {m : C.op ⊗ D ⟶ U}

/-- The ends of the relative inner Hom on a family of objects. -/
theorem lift_relativeHomEnds {T : SSet.{w + 1}} (q : T ⟶ (U ⊗ C).op) (r : T ⟶ D) :
    lift q r ≫ relativeHomEnds m =
      lift (q ≫ opFunctor.map (fst U C)) (lift (q ≫ opFunctor.map (snd U C)) r ≫ m) := by
  rw [relativeHomEnds, comp_lift, lift_fst_assoc, lift_whiskerRight_assoc]

/-- **The relative inner Hom of an action of stable infinity-categories that is exact in the second
variable is exact in each variable.** -/
theorem IsRelativeInnerHom.isRightExact (hU : IsStableCategory U) (hU' : HasSmallSimplices.{w} U)
    (hC : IsStableCategory C) (hD : IsStableCategory D) {k : D.op ⊗ D ⟶ kanComplexNerve.{w}}
    (hk : IsClassifiedBySpaces (twistedDiagonal D) k)
    (ha : ∀ u : U _⦋0⦌, SSet.IsRightExact (lift (SSet.const u) (𝟙 C) ≫ a))
    (hm : IsRelativeInnerHom a m) :
    (∀ y : D _⦋0⦌, SSet.IsRightExact (lift (𝟙 C.op) (SSet.const y) ≫ m)) ∧
      ∀ x : C.op _⦋0⦌, SSet.IsRightExact (lift (SSet.const x) (𝟙 D) ≫ m) := by
  have hC' := isStableCategory_op hC
  have := hU.quasicategory
  have := hC.quasicategory
  have := hD.quasicategory
  have := hC'.quasicategory
  have : Quasicategory D.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory (U ⊗ C) := quasicategory_tensor
  have : Quasicategory (U ⊗ C).op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory ((U ⊗ C).op ⊗ D) := quasicategory_tensor
  obtain ⟨j, hj⟩ := exists_isYonedaEmbedding_of_hasSmallSimplices hU'
  obtain ⟨i, rfl⟩ : ∃ i, adjointFunctor i = k :=
    ⟨curry k, by rw [adjointFunctor, InfinityFoundations.evaluation, ← uncurry_eq, uncurry_curry]⟩
  have e := areNaturallyEquivalent_iff_natEquiv.2
    (((isRelativeInnerHom_iff_isClassifiedBySpaces hj).1 hm).natEquiv
      (hk.comp (IsPullback.of_hasPullback (twistedDiagonal D) (opFunctor.map a ▷ D))))
  -- the maps from `u` to the relative inner Hom are the maps out of the values of the action
  have key : ∀ {T : SSet.{w + 1}} (u : U.op _⦋0⦌) (p : T ⟶ C.op) (r : T ⟶ D)
      (q : T ⟶ (U ⊗ C).op), q ≫ opFunctor.map (fst _ _) = SSet.const u →
      q ≫ opFunctor.map (snd _ _) = p →
      AreNaturallyEquivalent ((lift p r ≫ m) ≫ j ≫ evalAt kanComplexNerve.{w} u)
        (lift (q ≫ opFunctor.map a) r ≫ adjointFunctor i) := by
    intro T u p r q h₁ h₂
    have h := e.comp_left (lift q r)
    rw [← Category.assoc, lift_relativeHomEnds, h₁, h₂, lift_whiskerRight_assoc] at h
    rwa [← lift_const_adjointFunctor, comp_lift_assoc, SSet.comp_const, Category.comp_id]
  refine ⟨fun y => isRightExact_of_isLeftExact hC' hU
      (isLeftExact_of_forall_evalAt hU' hj fun u => ?_),
    fun x => isRightExact_of_isLeftExact hD hU (isLeftExact_of_forall_evalAt hU' hj fun u => ?_)⟩
  · let s : C ⟶ U ⊗ C := lift (SSet.const (opObjEquiv u)) (𝟙 C)
    refine isLeftExact_of_areNaturallyEquivalent (key u (𝟙 C.op) (SSet.const y) (opFunctor.map s)
      (by rw [← Functor.map_comp, lift_fst]; rfl)
      (by rw [← Functor.map_comp, lift_snd, CategoryTheory.Functor.map_id])) ?_
    rw [show lift (opFunctor.map s ≫ opFunctor.map a) (SSet.const y) =
        opFunctor.map (s ≫ a) ≫ lift (𝟙 D.op) (SSet.const y) by
      rw [comp_lift, Category.comp_id, SSet.comp_const, Functor.map_comp], Category.assoc]
    exact isLeftExact_comp (isLeftExact_op (ha _)) (isLeftExact_adjointFunctor_left hk y)
  · let v : (U ⊗ C).op _⦋0⦌ := (u, x)
    refine isLeftExact_of_areNaturallyEquivalent (key u (SSet.const x) (𝟙 D) (SSet.const v)
      (SSet.const_comp _ _) (SSet.const_comp _ _)) ?_
    rw [SSet.const_comp]
    exact isLeftExact_adjointFunctor_right hk _

/-- **The relative inner Hom of an action of spectra on a stable infinity-category, by a functor
that preserves colimits in each variable, is exact in each variable.** -/
theorem isRightExact_of_isRelativeInnerHom (hC : IsStableCategory C) {a : spectra.{w} ⊗ C ⟶ C}
    (ha : PreservesColimitsInEachVariable.{w} a) {k : C.op ⊗ C ⟶ kanComplexNerve.{w}}
    (hk : IsClassifiedBySpaces (twistedDiagonal C) k) {m : C.op ⊗ C ⟶ spectra.{w}}
    (hm : IsRelativeInnerHom a m) :
    (∀ y : C _⦋0⦌, SSet.IsRightExact (lift (𝟙 C.op) (SSet.const y) ≫ m)) ∧
      ∀ x : C.op _⦋0⦌, SSet.IsRightExact (lift (SSet.const x) (𝟙 C) ≫ m) := by
  have := hC.quasicategory
  exact hm.isRightExact isStableCategory_spectra hasSmallSimplices_spectra hC hC hk fun u =>
    (isRightExact_iff_isColimitCocone _).2 fun K _ h x hh =>
      (preservesSmallColimits_iff _).1 (ha.2 u) K (fun _ => inferInstance) h x hh

end FurtherNotions
