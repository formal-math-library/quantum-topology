import Canon.Lemmas.InfinityCat.Proofs.DualityPairing
import Canon.Lemmas.InfinityCat.Proofs.IdempotentObject
import Canon.Lemmas.InfinityCat.Proofs.PresheafOperad.ProductYoneda
import Canon.Lemmas.InfinityCat.Stable.LeftExactLiftEquivalence

/-!
# Presheaf categories are dual to themselves over the opposite category

Let `X` be the free cocompletion of a small infinity-category `C` and `Y` the infinity-category of
functors from `X` to spaces that preserve small colimits.  Evaluation `Y × X ⟶ Spaces` is a perfect
pairing: composition makes the functors `X ⟶ X` that preserve small colimits a tensor product of
`X` and `Y`, and the identity of `X` satisfies the triangle identities.  That composition is a
tensor product is seen on `C × Cᵒᵖ`, of which both sides are the free cocompletion.

See more: Lurie, *Higher algebra*, Section 4.8.1.

## Main definitions

* `InfinityCat.spacesAction`: the product of a space and a functor to spaces.

## Main results

* `InfinityCat.areNaturallyEquivalent_comp_spacesAction`: functors that preserve small colimits
  are linear over spaces.
* `InfinityCat.isPresentableTensorProduct_of_isFreeCocompletion`: a criterion for tensor products.
* `InfinityCat.exists_hasTriangleIdentities_of_isFreeCocompletion`: the perfect pairing.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open CobordismGeneral.Localisation (areNaturallyEquivalent_of_natEquiv)
open Supplements (IsFreeCocompletion)
open MonoidalClosed (curry uncurry)

noncomputable section

namespace InfinityCat

attribute [local instance] quasicategory_kanComplexNerve

/-! ### Spaces act on functors to spaces -/

/-- The product with the point is the identity of spaces. -/
theorem areNaturallyEquivalent_lift_point_comp_map :
    AreNaturallyEquivalent (lift (SSet.const kanComplexNerve.point.{w}) (𝟙 _) ≫ SpacesProduct.map)
      (𝟙 kanComplexNerve.{w}) := by
  have hp : kanComplexNerve.point.{w} = CoherentNerve.vertexOf SpacesProduct.pointKan :=
    KanNerveConstColimit.eq_vertexOf _
  refine areNaturallyEquivalent_of_evalAt (isEquivalence_evalAt_point isPresentable_spaces) ?_
    (PresentableObj.preservesSmallColimits_id _) ?_
  · rw [SpacesProduct.lift_const_id_comp_map, preservesSmallColimits_iff]
    exact fun K _ h x hh => SpacesProduct.isColimitCocone_tensorLeft _ hh
  · let P := SpacesProduct.pointKan.{w}
    have h : SpacesProduct.projSnd P P ≫ SpacesProduct.diag P = 𝟙 _ :=
      SpacesProduct.hom_ext_app fun n x => Prod.ext
        (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
        (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
    have h' : SpacesProduct.diag P ≫ SpacesProduct.projSnd P P = 𝟙 _ :=
      SpacesProduct.hom_ext_app fun _ _ => rfl
    have e : (lift (SSet.const kanComplexNerve.point.{w}) (𝟙 _) ≫ SpacesProduct.map).app _
        kanComplexNerve.point.{w} = CoherentNerve.vertexOf (SpacesProduct.tensor P P) := by
      rw [SpacesProduct.lift_const_id_comp_map]
      exact KanNerveConstColimit.eq_vertexOf _
    rw [e, hp]
    exact ⟨⟨homotopyHom (SpacesProduct.edgeOfHom (SpacesProduct.projSnd P P)),
      homotopyHom (SpacesProduct.edgeOfHom (SpacesProduct.diag P)),
      (SpacesProduct.homotopyHom_edgeOfHom_comp _ _).trans
        (SpacesProduct.homotopyHom_eq_id_of_edgeOfHom _ (by rw [h])),
      (SpacesProduct.homotopyHom_edgeOfHom_comp _ _).trans
        (SpacesProduct.homotopyHom_eq_id_of_edgeOfHom _ (by rw [h']))⟩⟩

/-- The product of a space and a functor to spaces, value by value. -/
def spacesAction (A : SSet.{w + 1}) :
    kanComplexNerve.{w} ⊗ (ihom A).obj kanComplexNerve.{w} ⟶ (ihom A).obj kanComplexNerve.{w} :=
  curry (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ (ihom.ev A).app _) ≫
    SpacesProduct.map)

/-- The point acts as the identity. -/
theorem areNaturallyEquivalent_lift_point_comp_spacesAction (A : SSet.{w + 1}) :
    AreNaturallyEquivalent (lift (SSet.const kanComplexNerve.point.{w}) (𝟙 _) ≫ spacesAction A)
      (𝟙 _) := by
  have e : lift (SSet.const kanComplexNerve.point.{w}) (𝟙 _) ≫ spacesAction A =
      (ihom A).map (lift (SSet.const kanComplexNerve.point.{w}) (𝟙 _) ≫ SpacesProduct.map) := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, spacesAction, MonoidalClosed.uncurry_curry,
      ← Category.id_comp ((ihom A).map _), MonoidalClosed.uncurry_natural_right,
      MonoidalClosed.uncurry_id_eq_ev]
    ext m p
    rfl
  rw [e, ← (ihom A).map_id]
  exact areNaturallyEquivalent_lift_point_comp_map.ihom_map A

/-- The action preserves small colimits of spaces. -/
theorem preservesSmallColimits_lift_const_comp_spacesAction {A : SSet.{w + 1}} [Quasicategory A]
    (f : ((ihom A).obj kanComplexNerve.{w}) _⦋0⦌) :
    SSet.PreservesSmallColimits.{w} (lift (𝟙 _) (SSet.const f) ≫ spacesAction A) := by
  refine (preservesSmallColimits_into_functors_iff
    (fun K hK => hasColimitsOfShape_of_isCocomplete isPresentable_spaces.1 hK) _).2 fun a => ?_
  have e : spacesAction A ≫ SSet.evalAt _ a = (_ ◁ SSet.evalAt _ a) ≫ SpacesProduct.map := by
    rw [comp_evalAt, spacesAction, MonoidalClosed.uncurry_curry]
    ext m p
    rfl
  rw [Category.assoc, e, lift_whiskerLeft_assoc, SSet.const_comp,
    SpacesProduct.lift_id_const_comp_map, preservesSmallColimits_iff]
  exact fun K _ h x hh => SpacesProduct.isColimitCocone_tensorRight _ hh

/-- **Functors to presheaves that preserve small colimits are linear over spaces.** -/
theorem areNaturallyEquivalent_comp_spacesAction {A X : SSet.{w + 1}} [Quasicategory A]
    (hA : ∀ n, Small.{w} (A.obj n)) {a : kanComplexNerve.{w} ⊗ X ⟶ X}
    (ha : ∀ x, SSet.PreservesSmallColimits.{w} (lift (𝟙 _) (SSet.const x) ≫ a))
    (hη : AreNaturallyEquivalent (lift (SSet.const kanComplexNerve.point.{w}) (𝟙 X) ≫ a) (𝟙 X))
    {L : X ⟶ (ihom A).obj kanComplexNerve.{w}} (hL : SSet.PreservesSmallColimits.{w} L) :
    AreNaturallyEquivalent (a ≫ L) ((_ ◁ L) ≫ spacesAction A) := by
  refine areNaturallyEquivalent_of_evaluation
    (isEquivalence_evalAt_point (isPresentable_functors hA isPresentable_spaces)) (fun x => ?_)
    (fun x => ?_) ?_
  · rw [← Category.assoc]
    exact PresentableObj.preservesSmallColimits_comp (ha x) hL
  · rw [lift_whiskerLeft_assoc, SSet.const_comp]
    exact preservesSmallColimits_lift_const_comp_spacesAction _
  · have e : lift (SSet.const kanComplexNerve.point.{w}) (𝟙 X) ≫ (_ ◁ L) ≫ spacesAction A =
        L ≫ lift (SSet.const kanComplexNerve.point.{w}) (𝟙 _) ≫ spacesAction A := by
      ext m x
      rfl
    rw [e, ← Category.assoc]
    have h₁ := hη.comp_right L
    have h₂ := (areNaturallyEquivalent_lift_point_comp_spacesAction A).comp_left L
    rw [Category.id_comp] at h₁
    rw [Category.comp_id] at h₂
    exact h₁.trans h₂.symm

/-! ### Tensor products and free cocompletions -/

/-- **A criterion for tensor products.**  A functor of two variables that preserves small colimits
in each is a tensor product if its restriction to categories that generate the variables freely
generates the target freely. -/
theorem isPresentableTensorProduct_of_isFreeCocompletion {C D X Y T : SSet.{w + 1}}
    [Quasicategory X] [Quasicategory Y] [Quasicategory T] {i : C ⟶ X} {j : D ⟶ Y} {P : X ⊗ Y ⟶ T}
    (hi : IsFreeCocompletion.{w} i) (hj : IsFreeCocompletion.{w} j) (hY : IsPresentable.{w} Y)
    (hT : IsPresentable.{w} T) (hP : PreservesColimitsInEachVariable.{w} P)
    (h : IsFreeCocompletion.{w} ((i ⊗ₘ j) ≫ P)) : IsPresentableTensorProduct.{w} P := by
  refine ⟨⟨inferInstance, hT⟩, hP, fun E _ hE => ?_⟩
  rw [biCocontinuousFunctors_eq, cocontinuousFunctors_eq]
  have hE' (K : SSet.{w + 1}) (hK : ∀ n, Small.{w} (K.obj n)) : HasColimitsOfShape K E :=
    hE.hasColimitsOfShape hK
  let R : (fullSubcomplex _ (cocontinuousMaps.{w} T E) : SSet.{w + 1}) ⟶
      (fullSubcomplex _ (separatelyCocontinuousMaps.{w} X Y E) : SSet.{w + 1}) :=
    Subcomplex.lift ((fullSubcomplex _ (cocontinuousMaps.{w} T E)).ι ≫
      (MonoidalClosed.pre P).app E) (range_le_fullSubcomplex _ fun x => by
        rw [NatTrans.comp_app_apply]
        change PreservesColimitsInEachVariable.{w} (homOfVertex _)
        rw [homOfVertex_pre_app_vertex]
        exact hP.comp ((vertex_mem_fullSubcomplex_iff _).1 x.2))
  have hR : R ≫ (fullSubcomplex _ _).ι = (fullSubcomplex _ _).ι ≫ (MonoidalClosed.pre P).app E :=
    Subcomplex.lift_ι _ _
  refine ⟨R, hR, ?_⟩
  have : Quasicategory (fullSubcomplex _ (cocontinuousMaps.{w} Y E) : SSet.{w + 1}) :=
    quasicategory_fullSubcomplex _
  have hYE := isPresentable_cocontinuousMaps_of_isPresentable.{w, w + 1} hY hE
  obtain ⟨e, he⟩ := exists_restrictionOn_tensor_eq hE' i j
  have : IsIso (uncurryFunctors C D E) := inferInstanceAs (IsIso (curryFunctorsIso C D E).inv)
  have h₁ : IsEquivalence (restrictionOn (i ⊗ₘ j) (separatelyCocontinuousMaps.{w} X Y E)) := by
    rw [← he]
    exact (isEquivalence_of_isIso e.hom).comp ((hi.isEquivalence hYE.1).comp
      (((hj.isEquivalence hE.1).ihom_map C).comp (isEquivalence_of_isIso _)))
  refine IsEquivalence.of_comp_right h₁ ?_
  have e' : R ≫ restrictionOn (i ⊗ₘ j) (separatelyCocontinuousMaps.{w} X Y E) =
      restrictionOn ((i ⊗ₘ j) ≫ P) (cocontinuousMaps.{w} T E) := by
    rw [restrictionOn, restrictionOn, reassoc_of% hR, MonoidalClosed.pre_map, NatTrans.comp_app]
  exact e' ▸ h.isEquivalence hE.1

/-! ### The perfect pairing -/

section Pairing

variable {X : SSet.{w + 1}} [Quasicategory X]

variable (X) in
/-- The functors to spaces that preserve small colimits. -/
abbrev spacesDual : SSet.{w + 1} :=
  fullSubcomplex _ (cocontinuousMaps.{w} X kanComplexNerve.{w})

variable (X) in
/-- The evaluation of functors to spaces. -/
def spacesPairing : spacesDual X ⊗ X ⟶ kanComplexNerve.{w} :=
  (β_ _ _).hom ≫ uncurry (fullSubcomplex _ (cocontinuousMaps.{w} X kanComplexNerve.{w})).ι

/-- Evaluation preserves small colimits in each variable. -/
theorem preservesColimitsInEachVariable_spacesPairing :
    PreservesColimitsInEachVariable.{w} (spacesPairing X) := by
  refine ⟨fun x => ?_, fun f => ?_⟩
  · rw [spacesPairing, ← Category.assoc, lift_braiding_hom, ← comp_evalAt]
    exact preservesSmallColimits_cocontinuous_ι
      (fun K hK => hasColimitsOfShape_of_isCocomplete isPresentable_spaces.1 hK) x
  · rw [spacesPairing, ← Category.assoc, lift_braiding_hom, ← homOfVertex_app_eq]
    exact (vertex_mem_fullSubcomplex_iff _).1 f.2

omit [Quasicategory X] in
/-- The functors named by the objects of the dual are the values of the pairing. -/
theorem id_comp_spacesDual_ι : 𝟙 (spacesDual X) ≫
    (fullSubcomplex _ (cocontinuousMaps.{w} X kanComplexNerve.{w})).ι =
      curry ((β_ X (spacesDual X)).hom ≫ spacesPairing X) := by
  rw [spacesPairing, SymmetricCategory.symmetry_assoc, MonoidalClosed.curry_uncurry,
    Category.id_comp]

/-- **The endofunctors of a free cocompletion are generated by `D × Dᵒᵖ`.**  The opposite category
generates the dual freely, and composition carries the product to a free cocompletion. -/
theorem exists_isFreeCocompletion_compositionHom {D : SSet.{w + 1}} [Quasicategory D]
    [∀ n, Small.{w} (D.obj n)] (hX : IsPresentable.{w} X) {j : D ⟶ X}
    (hj : IsFreeCocompletion.{w} j) {a : kanComplexNerve.{w} ⊗ X ⟶ X}
    (ha : PreservesColimitsInEachVariable.{w} a)
    (hη : AreNaturallyEquivalent (lift (SSet.const kanComplexNerve.point.{w}) (𝟙 X) ≫ a) (𝟙 X))
    {κ : X ⟶ (fullSubcomplex _ (cocontinuousMaps.{w} kanComplexNerve.{w} X) : SSet.{w + 1})}
    (hκ : κ ≫ (fullSubcomplex _ (cocontinuousMaps.{w} kanComplexNerve.{w} X)).ι = curry a) :
    ∃ j' : D.op ⟶ spacesDual X, IsFreeCocompletion.{w} j' ∧
      IsFreeCocompletion.{w} ((j ⊗ₘ j') ≫ (κ ▷ spacesDual X) ≫ (_ ◁ 𝟙 (spacesDual X)) ≫
        compositionHom.{w} X kanComplexNerve.{w} X) := by
  have : Quasicategory D.op := JoyalHorn.quasicategory_op
  have hD' : ∀ n, Small.{w} (D.op.obj n) := fun n => small_map (SSet.opObjEquiv (X := D) (n := n))
  have : Quasicategory (presheaves.{w} D) := inferInstance
  obtain ⟨y, hy⟩ := InfinityFoundations.exists_isYonedaEmbedding D
  let F := InfinityFoundations.adjointFunctor y
  have hF : InfinityFoundations.IsClassifiedBySpaces D.twistedDiagonal F := hy
  obtain ⟨L, hL, eL⟩ := hj.exists_isEquivalence
    (Supplements.isFreeCocompletion_of_isYonedaEmbedding hy) hX.1
    (isPresentable_presheaves_small D ‹_›).1
  replace eL := areNaturallyEquivalent_of_natEquiv eL
  -- the dual is generated by the opposite category
  let r := restrictionOn j (cocontinuousMaps.{w} X kanComplexNerve.{w})
  have hr : IsEquivalence r := hj.isEquivalence isPresentable_spaces.1
  obtain ⟨hq, -, r', h₁, h₂⟩ := id hr
  let j' : D.op ⟶ spacesDual X := curry ((β_ D D.op).hom ≫ F) ≫ r'
  have hj' : IsFreeCocompletion.{w} j' := (isFreeCocompletion_curry_braiding hF).comp_right
    ⟨inferInstance, hq, r, h₂.symm, h₁.symm⟩
  have ej' : AreNaturallyEquivalent (j' ≫ r) (curry ((β_ D D.op).hom ≫ F)) := by
    simpa only [j', Category.assoc, Category.comp_id] using h₂.comp_left _
  refine ⟨j', hj', ?_⟩
  -- the endofunctors, as functors of two variables
  let P := (κ ▷ spacesDual X) ≫ (_ ◁ 𝟙 (spacesDual X)) ≫ compositionHom.{w} X kanComplexNerve.{w} X
  let Φ := restrictionOn j (cocontinuousMaps.{w} X X) ≫ (ihom D).map L
  have hΦ : IsEquivalence Φ := (hj.isEquivalence hX.1).comp (hL.ihom_map D)
  obtain ⟨hq', -, Φ', k₁, k₂⟩ := id hΦ
  let s : D ⊗ (D ⊗ D.op) ⟶ kanComplexNerve.{w} :=
    lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ uncurry (j' ≫ r)
  have e₁ : ((j ⊗ₘ j') ≫ P) ≫ Φ = curry (lift s (snd _ _ ≫ fst _ _ ≫ j) ≫ a ≫ L) := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_curry, ← Category.assoc, MonoidalClosed.uncurry_natural_right,
      restrictionOn, ← Category.assoc, MonoidalClosed.uncurry_pre_app, Category.assoc (j ⊗ₘ j'),
      MonoidalClosed.uncurry_natural_left,
      uncurry_comp_compositionHom_ι hκ id_comp_spacesDual_ι]
    simp only [s, r, restrictionOn]
    rw [← Category.assoc j', MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left]
    ext m p
    rfl
  have e₂ : lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ (β_ D D.op).hom ≫ F)
      (snd _ _ ≫ fst _ _ ≫ y) ≫ spacesAction D.op =
        curry (lift (lift (snd _ _ ≫ snd _ _ ≫ snd _ _) (snd _ _ ≫ fst _ _) ≫ F)
          (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _) ≫ F) ≫ SpacesProduct.map) := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, spacesAction, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_curry]
    ext m p
    rfl
  have hs : AreNaturallyEquivalent s
      (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ (β_ D D.op).hom ≫ F) := by
    have h := (ej'.whiskerLeft D).comp_right ((ihom.ev D).app kanComplexNerve.{w})
    rw [← MonoidalClosed.uncurry_eq, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry] at h
    exact h.comp_left _
  have key : AreNaturallyEquivalent (lift s (snd _ _ ≫ fst _ _ ≫ j) ≫ a ≫ L)
      (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ (β_ D D.op).hom ≫ F)
        (snd _ _ ≫ fst _ _ ≫ y) ≫ spacesAction D.op) := by
    refine ((areNaturallyEquivalent_comp_spacesAction hD' ha.1 hη
      hL.preservesSmallColimits).comp_left _).trans ?_
    rw [lift_whiskerLeft_assoc]
    refine (hs.prod_lift ?_).comp_right _
    simpa only [Category.assoc] using (eL.comp_left (fst D D.op)).comp_left (snd D _)
  have h := key.curry_congr
  rw [← e₁, e₂] at h
  refine ((isFreeCocompletion_curry_product hF).comp_right
    (⟨inferInstance, hq', Φ, k₂.symm, k₁.symm⟩ : IsEquivalence Φ')).congr ?_
  refine (h.symm.comp_right Φ').trans ?_
  simpa only [Category.assoc, Category.comp_id] using k₁.symm.comp_left ((j ⊗ₘ j') ≫ P)

end Pairing

/-- **Presheaf categories are dualisable.**  A free cocompletion of a small infinity-category has a
perfect pairing with another presentable infinity-category. -/
theorem exists_hasTriangleIdentities_of_isFreeCocompletion {C : SSet.{w}} [Quasicategory C]
    {X : PresentableObj.{w, w + 1}} {j : SSet.uliftFunctor.{w + 1}.obj C ⟶ X.carrier}
    (hj : IsFreeCocompletion.{w} j) :
    ∃ (Y T : PresentableObj.{w, w + 1}) (P : X.carrier ⊗ Y.carrier ⟶ T.carrier)
      (a : kanComplexNerve.{w} ⊗ X.carrier ⟶ X.carrier)
      (b : kanComplexNerve.{w} ⊗ Y.carrier ⟶ Y.carrier)
      (e : Y.carrier ⊗ X.carrier ⟶ kanComplexNerve.{w}) (u : T.carrier _⦋0⦌),
      IsPresentableTensorProduct.{w} P ∧ PreservesColimitsInEachVariable.{w} e ∧
        PreservesColimitsInEachVariable.{w} a ∧
        AreNaturallyEquivalent (lift (SSet.const kanComplexNerve.point) (𝟙 _) ≫ a) (𝟙 _) ∧
        PreservesColimitsInEachVariable.{w} b ∧
        AreNaturallyEquivalent (lift (SSet.const kanComplexNerve.point) (𝟙 _) ≫ b) (𝟙 _) ∧
        HasTriangleIdentities.{w} P a b e u := by
  have : ∀ n, Small.{w} ((SSet.uliftFunctor.{w + 1}.obj C).obj n) := fun n =>
    inferInstanceAs (Small.{w} (ULift.{w + 1} (C.obj n)))
  have hX := X.isPresentable
  have hS := isPresentable_spaces.{w}
  have (A B : SSet.{w + 1}) [Quasicategory A] [Quasicategory B] :
      Quasicategory (fullSubcomplex _ (cocontinuousMaps.{w} A B) : SSet.{w + 1}) :=
    quasicategory_fullSubcomplex _
  have hY := isPresentable_cocontinuousMaps_of_isPresentable.{w, w + 1} hX hS
  have hT := isPresentable_cocontinuousMaps_of_isPresentable.{w, w + 1} hX hX
  obtain ⟨a, ηa, ha, hηa⟩ := exists_isUnitConstraint hX (isEquivalence_evalAt_point hX)
  obtain ⟨b, ηb, hb, hηb⟩ := exists_isUnitConstraint hY (isEquivalence_evalAt_point hY)
  obtain ⟨κ, u, hκ, hκe, h⟩ := exists_hasTriangleIdentities_compositionHom hS hX
    (isEquivalence_evalAt_point hX) (isEquivalence_evalAt_point hS) (spacesPairing X.carrier)
    preservesColimitsInEachVariable_spacesPairing (𝟙 _) id_comp_spacesDual_ι
    (isEquivalence_of_isIso _) ha ⟨ηa, hηa⟩ hb ⟨ηb, hηb⟩
  obtain ⟨j', hj', hP⟩ := exists_isFreeCocompletion_compositionHom hX hj ha ⟨ηa, hηa⟩ hκ
  have hc := preservesColimitsInEachVariable_compositionHom.{w} (A := X.carrier)
    (fun K hK => hasColimitsOfShape_of_isCocomplete hX.1 hK)
    (fun K hK => hasColimitsOfShape_of_isCocomplete hS.1 hK)
  exact ⟨⟨_, _, hY⟩, ⟨_, _, hT⟩, _, a, b, spacesPairing X.carrier, u,
    isPresentableTensorProduct_of_isFreeCocompletion hj hj' hY hT
      ((hc.whiskerLeft_comp (PresentableObj.preservesSmallColimits_id _)).whiskerRight_comp
        hκe.preservesSmallColimits) hP,
    preservesColimitsInEachVariable_spacesPairing, ha, ⟨ηa, hηa⟩, hb, ⟨ηb, hηb⟩, h⟩

end InfinityCat
