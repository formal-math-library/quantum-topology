import Canon.CategoryTheory.Bicategory.IdempotentCompletion.Inclusion

/-!
# Separable monads in an idempotent completion are separable monads underneath

A monad in the idempotent completion on a separable monad `P` has as underlying 1-morphism an
endomorphism of the object of `P`. Composing with the projection onto the relative composite
makes it a monad of the bicategory itself, and a separability section followed by the inclusion
of the relative composite is a separability section for it.

## Main definitions

* `HigherFusion.InnerMonad`: the data of a separable monad of the completion, in bimodule maps.
* `HigherFusion.InnerMonad.separableMonad`: the separable monad underneath.
-/

universe w v u

open CategoryTheory Bicategory MonadBimod IdempotentCompletion

namespace HigherFusion

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, IsIdempotentComplete (a ⟶ b)]

/-- A separable monad of the completion on `P`, written with the operations on bimodules. -/
structure InnerMonad (P : SeparableMonad B) where
  /-- The bimodule. -/
  M : MonadBimod P.p P.p
  /-- The multiplication. -/
  mul : comp M M ⟶ M
  /-- The unit. -/
  one : regular P.p ⟶ M
  /-- The left unit law. -/
  one_mul : whiskerRightHom one M ≫ mul = leftUnitorHom M
  /-- The right unit law. -/
  mul_one : whiskerLeftHom M one ≫ mul = rightUnitorHom M
  /-- Associativity. -/
  mul_assoc : whiskerRightHom mul M ≫ mul = assocHom M M M ≫ whiskerLeftHom M mul ≫ mul
  /-- The section of the multiplication. -/
  sec : M ⟶ comp M M
  /-- It is a section. -/
  sec_mul : sec ≫ mul = 𝟙 M
  /-- It commutes with the action of the monad on itself at the domain. -/
  mul_sec_dom : mul ≫ sec = whiskerLeftHom M sec ≫ assocInv M M M ≫ whiskerRightHom mul M
  /-- It commutes with the action of the monad on itself at the codomain. -/
  mul_sec_cod : mul ≫ sec = whiskerRightHom sec M ≫ assocHom M M M ≫ whiskerLeftHom M mul

namespace InnerMonad

variable {P : SeparableMonad B} (T : InnerMonad P)

/-- The multiplication underneath: the projection followed by the multiplication. -/
noncomputable def mulHom : T.M.X ≫ T.M.X ⟶ T.M.X := (rel T.M T.M).π ≫ T.mul.hom

/-- The unit underneath. -/
noncomputable def oneHom : 𝟙 P.obj ⟶ T.M.X := monadUnit P.p ≫ T.one.hom

/-- The section underneath. -/
noncomputable def secHom : T.M.X ⟶ T.M.X ≫ T.M.X := T.sec.hom ≫ (rel T.M T.M).ι

/-- The multiplication as a map of bimodules from the composite. -/
noncomputable def mulBimodHom : T.M.composite T.M ⟶ T.M := (rel T.M T.M).πHom ≫ T.mul

/-- The multiplication underneath is linear at the domain. -/
@[reassoc]
theorem actDom_mulHom : (α_ P.p T.M.X T.M.X).inv ≫ T.M.actDom ▷ T.M.X ≫ T.mulHom =
    P.p ◁ T.mulHom ≫ T.M.actDom :=
  (Category.assoc _ _ _).symm.trans T.mulBimodHom.commDom

/-- The multiplication underneath is linear at the codomain. -/
@[reassoc]
theorem actCod_mulHom : (α_ T.M.X T.M.X P.p).hom ≫ T.M.X ◁ T.M.actCod ≫ T.mulHom =
    T.mulHom ▷ P.p ≫ T.M.actCod :=
  (Category.assoc _ _ _).symm.trans T.mulBimodHom.commCod

/-- The multiplication underneath is balanced over `P`. -/
@[reassoc]
theorem balanced_mulHom : (α_ T.M.X P.p T.M.X).inv ≫ T.M.actCod ▷ T.M.X ≫ T.mulHom =
    T.M.X ◁ T.M.actDom ≫ T.mulHom := by
  simp only [mulHom, reassoc_of% (rel T.M T.M).balanced]

/-- The multiplication underneath is associative. -/
@[reassoc]
theorem mulHom_assoc : T.mulHom ▷ T.M.X ≫ T.mulHom =
    (α_ T.M.X T.M.X T.M.X).hom ≫ T.M.X ◁ T.mulHom ≫ T.mulHom := by
  have h := congrArg (fun f => (rel T.M T.M).π ▷ T.M.X ≫ (rel (comp T.M T.M) T.M).π ≫
    MonadBimod.Hom.hom f) T.mul_assoc
  simp only [comp_hom', π_whiskerRightHom_assoc, π_assocHom_assoc,
    π_whiskerLeftHom_assoc] at h
  simp only [mulHom, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  exact h

/-- The unit of the completion monad is a left unit underneath. -/
@[reassoc]
theorem one_mulHom : T.one.hom ▷ T.M.X ≫ T.mulHom = T.M.actDom := by
  have h := congrArg (fun f => (rel (regular P.p) T.M).π ≫ MonadBimod.Hom.hom f) T.one_mul
  simp only [comp_hom', π_whiskerRightHom_assoc, π_leftUnitorHom] at h
  exact h

/-- The unit of the completion monad is a right unit underneath. -/
@[reassoc]
theorem mulHom_one : T.M.X ◁ T.one.hom ≫ T.mulHom = T.M.actCod := by
  have h := congrArg (fun f => (rel T.M (regular P.p)).π ≫ MonadBimod.Hom.hom f) T.mul_one
  simp only [comp_hom', π_whiskerLeftHom_assoc, π_rightUnitorHom] at h
  exact h

/-- The left unit law underneath. -/
@[reassoc]
theorem oneHom_mulHom : (λ_ T.M.X).inv ≫ T.oneHom ▷ T.M.X ≫ T.mulHom = 𝟙 T.M.X := by
  rw [oneHom, comp_whiskerRight, Category.assoc, one_mulHom, T.M.one_actDom]

/-- The right unit law underneath. -/
@[reassoc]
theorem mulHom_oneHom : (ρ_ T.M.X).inv ≫ T.M.X ◁ T.oneHom ≫ T.mulHom = 𝟙 T.M.X := by
  rw [oneHom, Bicategory.whiskerLeft_comp, Category.assoc, mulHom_one, T.M.actCod_one]

/-- The section underneath splits the multiplication. -/
theorem secHom_mulHom : T.secHom ≫ T.mulHom = 𝟙 T.M.X := by
  have h := congrArg MonadBimod.Hom.hom T.sec_mul
  simp only [comp_hom', id_hom'] at h
  rw [secHom, mulHom, Category.assoc, reassoc_of% (rel T.M T.M).ι_π, h]

/-- The section followed by the projection is the section of the completion monad. -/
theorem secHom_π : T.secHom ≫ (rel T.M T.M).π = T.sec.hom := by
  rw [secHom, Category.assoc, (rel T.M T.M).ι_π, Category.comp_id]

/-- The section underneath absorbs the idempotent. -/
theorem secHom_relIdem :
    T.secHom ≫ relIdem P.sep T.M.toMonadLMod T.M.toMonadRMod = T.secHom := by
  rw [secHom, Category.assoc, (rel T.M T.M).ι_relIdem]

/-- The section underneath commutes with the action of the monad at the domain. -/
theorem mulHom_secHom_dom : T.mulHom ≫ T.secHom =
    T.M.X ◁ T.secHom ≫ (α_ T.M.X T.M.X T.M.X).inv ≫ T.mulHom ▷ T.M.X := by
  have h := congrArg (fun f => (rel T.M T.M).π ≫ MonadBimod.Hom.hom f ≫ (rel T.M T.M).ι)
    T.mul_sec_dom
  simp only [comp_hom', π_whiskerLeftHom_assoc, Category.assoc] at h
  rw [← secHom_π] at h
  simp only [Bicategory.whiskerLeft_comp, Category.assoc, π_assocInv_assoc,
    π_whiskerRightHom_assoc, (rel T.M T.M).π_ι] at h
  have h₁ := relIdem_naturality_left P.sep (Hom.toLModHom T.mulBimodHom) T.M.toMonadRMod
  have h₂ : relIdem P.sep (T.M.composite T.M).toMonadLMod T.M.toMonadRMod =
      (α_ T.M.X T.M.X T.M.X).hom ≫ T.M.X ◁ relIdem P.sep T.M.toMonadLMod T.M.toMonadRMod ≫
        (α_ T.M.X T.M.X T.M.X).inv :=
    relIdem_compFunctor_left P.sep T.M.toMonadLMod T.M.toMonadRMod T.M.X
  simp only [mulBimodHom, Hom.toLModHom_hom, comp_hom', RelativeComposite.πHom_hom] at h₁
  erw [← comp_whiskerRight_assoc] at h
  erw [← h₁, h₂] at h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Bicategory.whiskerLeft_comp_assoc,
    secHom_relIdem] at h
  simpa only [mulHom, secHom, Category.assoc] using h

/-- The section underneath commutes with the action of the monad at the codomain. -/
theorem mulHom_secHom_cod : T.mulHom ≫ T.secHom =
    T.secHom ▷ T.M.X ≫ (α_ T.M.X T.M.X T.M.X).hom ≫ T.M.X ◁ T.mulHom := by
  have h := congrArg (fun f => (rel T.M T.M).π ≫ MonadBimod.Hom.hom f ≫ (rel T.M T.M).ι)
    T.mul_sec_cod
  simp only [comp_hom', π_whiskerRightHom_assoc, Category.assoc] at h
  rw [← secHom_π] at h
  simp only [comp_whiskerRight, Category.assoc, π_assocHom_assoc,
    π_whiskerLeftHom_assoc, (rel T.M T.M).π_ι] at h
  have h₁ := relIdem_naturality_right P.sep T.M.toMonadLMod (Hom.toRModHom T.mulBimodHom)
  have h₂ : relIdem P.sep T.M.toMonadLMod (T.M.composite T.M).toMonadRMod =
      (α_ T.M.X T.M.X T.M.X).inv ≫ relIdem P.sep T.M.toMonadLMod T.M.toMonadRMod ▷ T.M.X ≫
        (α_ T.M.X T.M.X T.M.X).hom :=
    relIdem_compFunctor_right P.sep T.M.toMonadLMod T.M.toMonadRMod T.M.X
  simp only [mulBimodHom, Hom.toRModHom_hom, comp_hom', RelativeComposite.πHom_hom] at h₁
  erw [← Bicategory.whiskerLeft_comp_assoc] at h
  erw [← h₁, h₂] at h
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
    secHom_relIdem] at h
  simpa only [mulHom, secHom, Category.assoc] using h

/-- The monad underneath. -/
@[reducible]
noncomputable def monObjUnder : MonObj T.M.X :=
  { one := T.oneHom
    mul := T.mulHom
    one_mul := (Iso.inv_comp_eq _).mp T.oneHom_mulHom |>.trans (Category.comp_id _)
    mul_one := (Iso.inv_comp_eq _).mp T.mulHom_oneHom |>.trans (Category.comp_id _)
    mul_assoc := T.mulHom_assoc }

/-- The separable monad underneath. -/
@[reducible]
noncomputable def separableMonad : SeparableMonad B :=
  { obj := P.obj
    p := T.M.X
    monObj := T.monObjUnder
    separable :=
      ⟨@SeparabilitySection.mk _ _ _ T.M.X T.monObjUnder T.secHom T.secHom_mulHom
        T.mulHom_secHom_dom T.mulHom_secHom_cod⟩ }

end InnerMonad

end HigherFusion
