/-
Ambidextrous objects of a ribbon category and ambidextrous traces on one object.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.RibbonTraces
import Canon.Lemmas.ModifiedTrace.DualTrace

/-!
# Ambidextrous objects through ambidextrous traces

In a pivotal category an object `V` is left (right) ambidextrous when it is simple and the form
`⟨ ⟩` with `f = ⟨f⟩ • 𝟙 V` is a left (right) ambidextrous trace on the class whose only member
is `V`. For the endomorphisms `f` of `V ⊗ Vᘁ` (of `Vᘁ ⊗ V`) this law compares the value on the
endomorphism that is left when `Vᘁ` is closed with the value on the one that is left when `V` is
closed and the dual strand turned round.

In a ribbon category both conditions are equivalent to `ModifiedTrace.IsAmbidextrous`, which asks
that the two partial traces of every endomorphism of `V ⊗ V` agree. The endomorphisms of `X ⊗ Y`
and those of `Xᘁ ⊗ Y` correspond by turning round the strand `X`, so that its two ends cross; this
partial transposition carries the partial trace over `X` to the partial trace over `Xᘁ` and the
partial trace over `Y` to its dual. So the two laws for a pair of objects are the same law for the
endomorphisms of `X ⊗ Y`, for arbitrary functions on the endomorphisms of `X` and of `Y`.

## Main definitions

* `partialTranspose θ X Y`: the bijection `End (X ⊗ Y) ≃ End (Xᘁ ⊗ Y)`.
* `simpleForm h`: the form `⟨ ⟩` of a simple object.
* `IsLeftAmbidextrous k V`, `IsRightAmbidextrous k V`: left and right ambidextrous objects of a
  pivotal category.

## Main results

* `isAmbidextrous_iff_isRightAmbidextrous`, `isAmbidextrous_iff_isLeftAmbidextrous`: in a ribbon
  category the ambidextrous objects are the right ambidextrous and the left ambidextrous ones.
* `isAmbidextrous_iff_isAmbidextrousTrace`: a simple object is ambidextrous when its form is an
  ambidextrous trace on it.
-/

open CategoryTheory MonoidalCategory PivotalCategoryB TensorCat ModifiedTrace

universe w v u

namespace FurtherNotions.AmbidextrousObject

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The isomorphism `X ⊗ Xᘁ ≅ Xᘁ ⊗ X` made of the automorphism `θ` of `X` and the braiding. -/
def turnIso (θ : 𝟭 C ≅ 𝟭 C) (X : C) : X ⊗ (Xᘁ : C) ≅ (Xᘁ : C) ⊗ X :=
  whiskerRightIso (θ.app X) (Xᘁ : C) ≪≫ β_ X (Xᘁ : C)

/-- `turnIso` carries the evaluation to the evaluation on the other side. -/
theorem turnIso_hom_comp_evaluation (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    (turnIso θ X).hom ≫ ε_ X (Xᘁ : C) = twistedEvaluation θ X := by
  simp [turnIso, twistedEvaluation]

/-- `turnIso` carries the coevaluation to the coevaluation on the other side. -/
theorem coevaluation_comp_turnIso_hom (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    η_ X (Xᘁ : C) ≫ (turnIso θ X).hom = twistedCoevaluation θ X := by
  simp [turnIso, twistedCoevaluation]

/-- An endomorphism of `X` passes through `turnIso`. -/
theorem whiskerRight_comp_turnIso_hom (θ : 𝟭 C ≅ 𝟭 C) {X : C} (a : X ⟶ X) :
    a ▷ (Xᘁ : C) ≫ (turnIso θ X).hom = (turnIso θ X).hom ≫ (Xᘁ : C) ◁ a := by
  have h := θ.hom.naturality a
  simp only [Functor.id_obj, Functor.id_map] at h
  simp [turnIso, ← MonoidalCategory.whiskerLeft_comp, h]

/-- The partial transposition of the endomorphisms of `X ⊗ Y` in the factor `X`: the strand `X` is
turned round into a strand `Xᘁ`, whose two ends cross. -/
def partialTranspose (θ : 𝟭 C ≅ 𝟭 C) (X Y : C) :
    (X ⊗ Y ⟶ X ⊗ Y) ≃ ((Xᘁ : C) ⊗ Y ⟶ (Xᘁ : C) ⊗ Y) :=
  letI := twistedPairing θ X
  ((tensorLeftHomEquiv Y (Xᘁ : C) X (X ⊗ Y)).trans
    ((Iso.refl Y).homCongr ((α_ (Xᘁ : C) X Y).symm ≪≫ whiskerRightIso (turnIso θ X).symm Y ≪≫
      α_ X (Xᘁ : C) Y))).trans
    (tensorLeftHomEquiv Y X (Xᘁ : C) ((Xᘁ : C) ⊗ Y)).symm

/-- An endomorphism of `X ⊗ Y` and its partial transpose agree, up to `turnIso`, when the strand
that enters the first factor is bent up. -/
theorem partialTranspose_spec (h : IsRibbon θ) {X Y : C} (g : X ⊗ Y ⟶ X ⊗ Y) :
    η_ X (Xᘁ : C) ▷ Y ≫ (α_ X (Xᘁ : C) Y).hom ≫ X ◁ partialTranspose θ X Y g ≫
        (α_ X (Xᘁ : C) Y).inv ≫ (turnIso θ X).hom ▷ Y =
      twistedCoevaluation θ X ▷ Y ≫ (α_ (Xᘁ : C) X Y).hom ≫ (Xᘁ : C) ◁ g ≫
        (α_ (Xᘁ : C) X Y).inv := by
  let _ := twistedPairing θ X
  have h1 := (tensorLeftHomEquiv Y X (Xᘁ : C) ((Xᘁ : C) ⊗ Y)).apply_symm_apply
    (((Iso.refl Y).homCongr ((α_ (Xᘁ : C) X Y).symm ≪≫ whiskerRightIso (turnIso θ X).symm Y ≪≫
      α_ X (Xᘁ : C) Y)) (tensorLeftHomEquiv Y (Xᘁ : C) X (X ⊗ Y) g))
  change tensorLeftHomEquiv Y X (Xᘁ : C) ((Xᘁ : C) ⊗ Y) (partialTranspose θ X Y g) = _ at h1
  rw [twistedCoevaluation_eq_coevaluation h, ← cancel_epi (λ_ Y).inv]
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk, Iso.homCongr_apply] at h1
  simp only [← Category.assoc] at h1 ⊢
  rw [h1]
  simp

/-- The partial transposition carries the partial trace over `X` to the one over `Xᘁ`. -/
theorem leftPartialTrace_partialTranspose (h : IsRibbon θ) {X Y : C} (g : X ⊗ Y ⟶ X ⊗ Y) :
    leftPartialTrace θ (Xᘁ : C) (partialTranspose θ X Y g) = leftPartialTrace θ X g := by
  let _ : ExactPairing (Xᘁ : C) X := twistedPairing θ X
  let _ : ExactPairing ((Xᘁ : C)ᘁ : C) (Xᘁ : C) := twistedPairing θ (Xᘁ : C)
  have h1 := partialTranspose_spec h g =≫ ε_ X (Xᘁ : C) ▷ Y
  simp only [Category.assoc, ← comp_whiskerRight, turnIso_hom_comp_evaluation] at h1
  rw [leftPartialTrace_eq h (Xᘁ : C),
    Pivotal.leftPartialTrace_eq_of_matesAgree (Xᘁ : C) ((Xᘁ : C)ᘁ : C) X
      (matesAgree_twistedPairing_rightDual h.1 X)]
  dsimp only [Pivotal.leftPartialTrace, leftPartialTrace]
  rw [← twistedEvaluation_eq_evaluation, reassoc_of% h1]

/-- The partial transposition carries the partial trace over `Y` to its dual. -/
theorem rightPartialTrace_partialTranspose (h : IsRibbon θ) {X Y : C} (g : X ⊗ Y ⟶ X ⊗ Y) :
    rightPartialTrace θ Y (partialTranspose θ X Y g) = (rightPartialTrace θ Y g)ᘁ := by
  let _ := fun Z : C => twistedPairing θ Z
  have h2 (Z W : C) (c : 𝟙_ C ⟶ Z ⊗ W) (f : W ⊗ Y ⟶ W ⊗ Y) : Pivotal.rightPartialTrace Y (Yᘁ : C)
      (c ▷ Y ≫ (α_ Z W Y).hom ≫ Z ◁ f ≫ (α_ Z W Y).inv) =
      c ≫ Z ◁ rightPartialTrace θ Y f := by
    rw [Pivotal.rightPartialTrace_comp_left, Pivotal.rightPartialTrace_whiskerLeft]
    rfl
  have h1 := congrArg (Pivotal.rightPartialTrace Y (Yᘁ : C)) (partialTranspose_spec h g)
  rw [h2] at h1
  have h3 := (h2 X (Xᘁ : C) (η_ X (Xᘁ : C)) (partialTranspose θ X Y g)) =≫ (turnIso θ X).hom
  rw [← Pivotal.rightPartialTrace_comp_right] at h3
  simp only [Category.assoc] at h1 h3
  rw [h1, ← coevaluation_comp_turnIso_hom, Category.assoc, ← whiskerRight_comp_turnIso_hom,
    ← Category.assoc, ← coevaluation_comp_rightAdjointMate, ← Category.assoc, cancel_mono] at h3
  rw [← cancel_epi (ρ_ (Xᘁ : C)).hom]
  refine (tensorLeftHomEquiv (𝟙_ C) X (Xᘁ : C) (Xᘁ : C)).injective ?_
  simpa [tensorLeftHomEquiv, unitors_inv_equal] using h3.symm

/-- A right partial trace does not change when the endomorphism is conjugated by the double
braiding. -/
theorem rightPartialTrace_conj_braiding (h : IsTwist θ) {A B : C} (f : A ⊗ B ⟶ A ⊗ B) :
    rightPartialTrace θ B ((β_ A B).hom ≫ (β_ B A).hom ≫ f ≫ (β_ B A).inv ≫ (β_ A B).inv) =
      rightPartialTrace θ B f := by
  let _ := fun Z : C => twistedPairing θ Z
  obtain ⟨a, ha⟩ : ∃ a : A ≅ A, a.hom = θ.hom.app A := ⟨θ.app A, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : B ≅ B, b.hom = θ.hom.app B := ⟨θ.app B, rfl⟩
  have hn := θ.hom.naturality f
  simp only [Functor.id_obj, Functor.id_map, h A B, ← ha, ← hb] at hn
  have h1 : (β_ A B).hom ≫ (β_ B A).hom ≫ f ≫ (β_ B A).inv ≫ (β_ A B).inv =
      A ◁ b.inv ≫ (a.inv ▷ B ≫ f ≫ a.hom ▷ B) ≫ A ◁ b.hom := by
    have h2 : (a.hom ⊗ₘ b.hom) ≫ (β_ A B).hom ≫ (β_ B A).hom =
        (β_ A B).hom ≫ (β_ B A).hom ≫ (a.hom ⊗ₘ b.hom) := by
      simp [BraidedCategory.braiding_naturality, BraidedCategory.braiding_naturality_assoc]
    rw [← cancel_epi (a.hom ⊗ₘ b.hom), ← cancel_mono ((β_ A B).hom ≫ (β_ B A).hom)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% h2, ← tensorHom_def_assoc, h2, hn, tensorHom_def]
    simp
  change Pivotal.rightPartialTrace B (Bᘁ : C) _ = Pivotal.rightPartialTrace B (Bᘁ : C) f
  rw [h1, Pivotal.rightPartialTrace_cyclic B (Bᘁ : C) B (Bᘁ : C) b.inv
    (matesAgree_twistedPairing θ _), Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id,
    Pivotal.rightPartialTrace_comp_left, Pivotal.rightPartialTrace_comp_right]
  rw [Iso.inv_comp_eq, ha]
  exact θ.hom.naturality _

/-- The left partial trace of an endomorphism is the right partial trace of its conjugate by the
braiding. -/
theorem leftPartialTrace_eq_conj_braiding (θ : 𝟭 C ≅ 𝟭 C) {A B : C} (f : A ⊗ B ⟶ A ⊗ B) :
    leftPartialTrace θ A f = rightPartialTrace θ A ((β_ B A).hom ≫ f ≫ (β_ B A).inv) :=
  Pivotal.leftClosure_eq_rightPartialTrace_braiding A (Aᘁ : C) (θ.app A) f

/-- In a ribbon category the right partial trace of an endomorphism is the left partial trace of its
conjugate by the braiding. -/
theorem rightPartialTrace_eq_conj_braiding (h : IsTwist θ) {A B : C} (f : A ⊗ B ⟶ A ⊗ B) :
    rightPartialTrace θ B f = leftPartialTrace θ B ((β_ B A).hom ≫ f ≫ (β_ B A).inv) := by
  rw [leftPartialTrace_eq_conj_braiding, ← rightPartialTrace_conj_braiding h f]
  simp

variable {T : Type w} (h : IsRibbon θ) {X Y : C} (s : (X ⟶ X) → T) (t : (Y ⟶ Y) → T)

include h in
/-- The law of a right ambidextrous trace for a pair of objects of a ribbon category compares the
two partial traces of the endomorphisms of their tensor product. -/
theorem rightLaw_iff :
    (letI := twistPivotal θ h.1; ∀ f : (Xᘁ : C) ⊗ Y ⟶ (Xᘁ : C) ⊗ Y,
      s ((pivotalIso X).hom ≫ (partialTracePlus pivotalNatIso f)ᘁ ≫ (pivotalIso X).inv) =
        t (partialTraceMinus pivotalNatIso f)) ↔
      ∀ g : X ⊗ Y ⟶ X ⊗ Y, s (rightPartialTrace θ Y g) = t (leftPartialTrace θ X g) := by
  let _ := twistPivotal θ h.1
  refine ((partialTranspose θ X Y).forall_congr fun {g} => ?_).symm
  rw [partialTracePlus_eq_ptrRight, partialTraceMinus_eq_ptrLeft, ptrRight_twistPivotal h,
    ptrLeft_twistPivotal h, rightPartialTrace_partialTranspose h,
    leftPartialTrace_partialTranspose h, ← Category.assoc, ← pivotalIso_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

include h in
/-- The law of a left ambidextrous trace for a pair of objects of a ribbon category is the one of a
right ambidextrous trace. -/
theorem leftLaw_iff :
    (letI := twistPivotal θ h.1; ∀ f : Y ⊗ (Xᘁ : C) ⟶ Y ⊗ (Xᘁ : C),
      s ((pivotalIso X).hom ≫ (partialTraceMinus pivotalNatIso f)ᘁ ≫ (pivotalIso X).inv) =
        t (partialTracePlus pivotalNatIso f)) ↔
      ∀ g : X ⊗ Y ⟶ X ⊗ Y, s (rightPartialTrace θ Y g) = t (leftPartialTrace θ X g) := by
  let _ := twistPivotal θ h.1
  rw [← rightLaw_iff h s t]
  refine ((β_ (Xᘁ : C) Y).symm.homCongr (β_ (Xᘁ : C) Y).symm).forall_congr fun {f} => ?_
  rw [Iso.homCongr_apply, Iso.symm_inv, Iso.symm_hom]
  simp only [partialTracePlus_eq_ptrRight, partialTraceMinus_eq_ptrLeft, ptrRight_twistPivotal h,
    ptrLeft_twistPivotal h]
  rw [leftPartialTrace_eq_conj_braiding θ f, rightPartialTrace_eq_conj_braiding h.1 f]

end Ribbon

section Objects

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

variable {k} in
/-- The form `⟨ ⟩` of a simple object `V`: the inverse of the bijection `a ↦ a • 𝟙 V`. -/
noncomputable def simpleForm {V : C} (h : IsSimple k V) : (V ⟶ V) →ₗ[k] k :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (V ⟶ V) (𝟙 V)) h).symm

variable {k} in
/-- An endomorphism of a simple object is the multiple of the identity by its form. -/
theorem simpleForm_smul_id {V : C} (h : IsSimple k V) (f : V ⟶ V) : simpleForm h f • 𝟙 V = f :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (V ⟶ V) (𝟙 V)) h).apply_symm_apply f

variable {k} in
/-- The form of a simple object is injective. -/
theorem simpleForm_injective {V : C} (h : IsSimple k V) : Function.Injective (simpleForm h) :=
  fun f g hfg => by rw [← simpleForm_smul_id h f, hfg, simpleForm_smul_id h g]

variable [MonoidalCategory C] [RightRigidCategory C]

/-- An object `V` of a pivotal category is *left ambidextrous* when it is simple and its form
`⟨ ⟩` is a left ambidextrous trace on `V` alone: it has the same value on the endomorphism of `V`
that is left when the factor `Vᘁ` of an endomorphism of `V ⊗ Vᘁ` is closed, and on the one that is
left when the factor `V` is closed and the other one turned round. -/
def IsLeftAmbidextrous [PivotalCategoryB C] (V : C) : Prop :=
  ∃ h : IsSimple k V, ∀ f : V ⊗ (Vᘁ : C) ⟶ V ⊗ (Vᘁ : C),
    simpleForm h ((pivotalIso V).hom ≫ (partialTraceMinus pivotalNatIso f)ᘁ ≫ (pivotalIso V).inv) =
      simpleForm h (partialTracePlus pivotalNatIso f)

/-- An object `V` of a pivotal category is *right ambidextrous* when it is simple and its form
`⟨ ⟩` is a right ambidextrous trace on `V` alone: the same condition for the endomorphisms of
`Vᘁ ⊗ V`. -/
def IsRightAmbidextrous [PivotalCategoryB C] (V : C) : Prop :=
  ∃ h : IsSimple k V, ∀ f : (Vᘁ : C) ⊗ V ⟶ (Vᘁ : C) ⊗ V,
    simpleForm h ((pivotalIso V).hom ≫ (partialTracePlus pivotalNatIso f)ᘁ ≫ (pivotalIso V).inv) =
      simpleForm h (partialTraceMinus pivotalNatIso f)

variable {k} in
/-- A simple object of a pivotal category is left and right ambidextrous when a family of forms with
its form `⟨ ⟩` at this object is an ambidextrous trace on it. -/
theorem isAmbidextrousTrace_iff [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {V : C} (hV : IsSimple k V) (t : ∀ X : C, (X ⟶ X) →ₗ[k] k) (ht : t V = simpleForm hV) :
    FurtherTheory.IsAmbidextrousTrace k (fun X => X = V) t ↔
      IsLeftAmbidextrous k V ∧ IsRightAmbidextrous k V := by
  refine ⟨fun h => ⟨⟨hV, ?_⟩, ⟨hV, ?_⟩⟩, fun ⟨⟨_, hl⟩, ⟨_, hr⟩⟩ => ⟨?_, ?_⟩⟩
  · simpa only [ht] using h.left V V rfl rfl
  · simpa only [ht] using h.right V V rfl rfl
  · rintro _ _ rfl rfl
    simpa only [ht] using hl
  · rintro _ _ rfl rfl
    simpa only [ht] using hr

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- In a ribbon category the ambidextrous objects are the right ambidextrous objects for the pivotal
structure of the twist. -/
theorem isAmbidextrous_iff_isRightAmbidextrous (h : IsRibbon θ) (V : C) :
    IsAmbidextrous k θ V ↔ @IsRightAmbidextrous k _ C _ _ _ _ _ (twistPivotal θ h.1) V :=
  ⟨fun ⟨_, hs, ha⟩ => ⟨hs, (rightLaw_iff h _ _).2 fun g => by rw [ha g]⟩,
    fun ⟨hs, hr⟩ => ⟨h, hs, fun g =>
      (simpleForm_injective hs ((rightLaw_iff h _ _).1 hr g)).symm⟩⟩

/-- In a ribbon category the ambidextrous objects are the left ambidextrous objects for the pivotal
structure of the twist. -/
theorem isAmbidextrous_iff_isLeftAmbidextrous (h : IsRibbon θ) (V : C) :
    IsAmbidextrous k θ V ↔ @IsLeftAmbidextrous k _ C _ _ _ _ _ (twistPivotal θ h.1) V :=
  ⟨fun ⟨_, hs, ha⟩ => ⟨hs, (leftLaw_iff h _ _).2 fun g => by rw [ha g]⟩,
    fun ⟨hs, hl⟩ => ⟨h, hs, fun g =>
      (simpleForm_injective hs ((leftLaw_iff h _ _).1 hl g)).symm⟩⟩

variable {k} in
/-- A simple object of a ribbon category is ambidextrous when a family of forms with its form `⟨ ⟩`
at this object is an ambidextrous trace on it. -/
theorem isAmbidextrous_iff_isAmbidextrousTrace [MonoidalPreadditive C] [MonoidalLinear k C]
    (h : IsRibbon θ) {V : C} (hV : IsSimple k V) (t : ∀ X : C, (X ⟶ X) →ₗ[k] k)
    (ht : t V = simpleForm hV) :
    IsAmbidextrous k θ V ↔ @FurtherTheory.IsAmbidextrousTrace k _ C _ _ _ _ _ _ _
      (twistPivotal θ h.1) (fun X => X = V) t := by
  let _ := twistPivotal θ h.1
  rw [isAmbidextrousTrace_iff hV t ht, ← isAmbidextrous_iff_isLeftAmbidextrous k h V,
    ← isAmbidextrous_iff_isRightAmbidextrous k h V, and_self]

end Objects

end FurtherNotions.AmbidextrousObject
