import Canon.Lemmas.FurtherNotions.ProperModule
import Canon.Lemmas.TensorCat.Equivalence.Linear
import Canon.Lemmas.TensorCat.UnitaryRestrict
import Canon.TensorCat.CStarPositive

/-!
# Signed copies of a unitary fusion category

Two copies of every object of a unitary fusion category, with the morphisms between them and the
dagger multiplied by `-1` on the morphisms from one copy to the other. The fusion category acts on
both copies alike, and the laws of a unitary module category hold except for positivity: for the
identity of the unit object from one copy to the other `f† ∘ f = -1`.

## Main definitions

* `FurtherNotions.SignedCopies C`: the category, with its dagger and the action of `C`.

## Main results

* `FurtherNotions.SignedCopies.isProperModuleCategory`: the laws that hold.
* `FurtherNotions.SignedCopies.not_isCStarPositive`: positivity does not.
-/

universe v u

noncomputable section

namespace FurtherNotions

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat DaggerCategory

/-- Two copies of every object of `C`. -/
def SignedCopies (C : Type u) : Type u :=
  C × Bool

namespace SignedCopies

/-- The sign of the morphisms between two copies: `-1` when they are different. -/
def sign (b b' : Bool) : ℂ :=
  if b = b' then 1 else -1

theorem sign_self (b : Bool) : sign b b = 1 :=
  if_pos rfl

theorem sign_mul_sign (a b c : Bool) : sign a b * sign b c = sign a c := by
  cases a <;> cases b <;> cases c <;> simp [sign]

theorem conj_sign (a b : Bool) : starRingEnd ℂ (sign a b) = sign a b := by
  unfold sign
  split <;> simp

variable {C : Type u} [Category.{v} C]

/-- The morphisms are those of the underlying objects. -/
instance : Category.{v} (SignedCopies C) where
  Hom X Y := X.1 ⟶ Y.1
  id X := 𝟙 X.1
  comp f g := CategoryStruct.comp (obj := C) f g

/-- An isomorphism of the underlying objects. -/
abbrev isoMk {X Y : SignedCopies C} (e : X.1 ≅ Y.1) : X ≅ Y where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

variable (C) in
/-- Forgetting the copy. -/
def forgetCopy : SignedCopies C ⥤ C where
  obj X := X.1
  map f := f

variable (C) in
theorem isEquivalence_forgetCopy : (forgetCopy C).IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun f => ⟨f, rfl⟩⟩
  essSurj := ⟨fun X => ⟨(X, false), ⟨Iso.refl X⟩⟩⟩

variable [Preadditive C]

instance : Preadditive (SignedCopies C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.1 ⟶ Y.1))
  add_comp _ _ _ f f' g := Preadditive.add_comp (C := C) _ _ _ f f' g
  comp_add _ _ _ f g g' := Preadditive.comp_add (C := C) _ _ _ f g g'

variable [Linear ℂ C]

instance : Linear ℂ (SignedCopies C) where
  homModule X Y := inferInstanceAs (Module ℂ (X.1 ⟶ Y.1))
  smul_comp _ _ _ r f g := Linear.smul_comp (C := C) _ _ _ r f g
  comp_smul _ _ _ f r g := Linear.comp_smul (C := C) _ _ _ f r g

/-- The dagger multiplied by `-1` on the morphisms from one copy to the other. -/
instance [DaggerCategory C] : DaggerCategory (SignedCopies C) where
  dagger {X Y} :=
    { toFun f := sign X.2 Y.2 • dagger (C := C) f
      map_add' f g := by
        change sign X.2 Y.2 • dagger (C := C) (f + g) = _
        rw [map_add, smul_add]
      map_smul' c f := by
        change sign X.2 Y.2 • dagger (C := C) (c • f) = _
        rw [map_smulₛₗ, smul_comm] }
  dagger_comp {X Y Z} f g := by
    change sign X.2 Z.2 • dagger (C := C) (CategoryStruct.comp (obj := C) f g) =
      CategoryStruct.comp (obj := C) (sign Y.2 Z.2 • dagger (C := C) g)
        (sign X.2 Y.2 • dagger (C := C) f)
    rw [DaggerCategory.dagger_comp, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm,
      sign_mul_sign]
  dagger_dagger {X Y} f := by
    change sign Y.2 X.2 • dagger (C := C) (sign X.2 Y.2 • dagger (C := C) f) = f
    rw [map_smulₛₗ, DaggerCategory.dagger_dagger, smul_smul, conj_sign, sign_mul_sign, sign_self,
      one_smul]

variable [MonoidalCategory C]

/-- The category acts on both copies by the tensor product. -/
instance : MonoidalLeftAction C (SignedCopies C) where
  actionObj c X := (c ⊗ X.1, X.2)
  actionHomLeft f X := f ▷ X.1
  actionHomRight c _ _ g := MonoidalCategory.whiskerLeft (C := C) c g
  actionHom f g := MonoidalCategory.tensorHom (C := C) f g
  actionAssocIso c c' X := isoMk (α_ c c' X.1)
  actionUnitIso X := isoMk (λ_ X.1)
  actionHom_def f g := tensorHom_def (C := C) f g
  actionHomRight_id c X := whiskerLeft_id c X.1
  id_actionHomLeft c X := id_whiskerRight c X.1
  actionHom_comp f₁ f₂ g₁ g₂ := (tensorHom_comp_tensorHom (C := C) f₁ g₁ f₂ g₂).symm
  actionAssocIso_hom_naturality f g h := associator_naturality (C := C) f g h
  actionUnitIso_hom_naturality f := (leftUnitor_naturality (C := C) f).symm
  whiskerLeft_actionHomLeft c _ _ f X := whisker_assoc c f X.1
  whiskerRight_actionHomLeft c f X := whiskerRight_tensor_symm f c X.1
  associator_actionHom c₁ c₂ c₃ X := pentagon c₁ c₂ c₃ X.1
  leftUnitor_actionHom c X := leftUnitor_whiskerRight c X.1
  rightUnitor_actionHom c X := (triangle c X.1).symm

variable [IsFusion ℂ C]

variable (C) in
/-- The copies form a finite semisimple category, as `C` does. -/
theorem isFiniteAbelian_and_isSemisimple :
    IsFiniteAbelian ℂ (SignedCopies C) ∧ IsSemisimple (SignedCopies C) := by
  have := isEquivalence_forgetCopy C
  have : (forgetCopy C).asEquivalence.functor.Additive := ⟨fun {_ _} {_ _} => rfl⟩
  have : (forgetCopy C).asEquivalence.functor.Linear ℂ := { map_smul := fun _ _ => rfl }
  have : (forgetCopy C).asEquivalence.symm.functor.Additive :=
    (forgetCopy C).asEquivalence.inverse_additive
  have : (forgetCopy C).asEquivalence.symm.functor.Linear ℂ :=
    (forgetCopy C).asEquivalence.inverseLinear ℂ
  exact ⟨IsFiniteAbelian.of_equivalence ℂ (forgetCopy C).asEquivalence.symm,
    IsSemisimple.of_isEquivalence (forgetCopy C).inv⟩

variable [DaggerCategory C]

variable (C) in
/-- The signed copies are not C*-positive: the identity of the unit object from one copy to the
other has `f† ∘ f = -1`, which is no `g† ∘ g`. -/
theorem not_isCStarPositive : ¬ IsCStarPositive (SignedCopies C) := by
  intro h
  obtain ⟨g, hg⟩ := h (X := (𝟙_ C, false)) (Y := (𝟙_ C, true)) (𝟙 (𝟙_ C))
  change 𝟙 (𝟙_ C) ≫ (sign false true • dagger (𝟙 (𝟙_ C))) =
    CategoryStruct.comp (obj := C) g (sign false false • dagger (C := C) g) at hg
  obtain ⟨hinj, hsurj⟩ := IsFusion.unit_end (k := ℂ) (C := C)
  obtain ⟨c, rfl⟩ := hsurj g
  rw [Algebra.algebraMap_eq_smul_one] at hg
  change _ = (c • 𝟙 (𝟙_ C)) ≫ (sign false false • dagger (c • 𝟙 (𝟙_ C))) at hg
  rw [map_smulₛₗ, DaggerCategory.dagger_id, sign_self, one_smul, Linear.comp_smul,
    Linear.comp_smul, Category.comp_id, Category.comp_id, smul_smul] at hg
  have h2 : sign false true = starRingEnd ℂ c * c := hinj <| by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact hg
  have h3 := congrArg Complex.re h2
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re] at h3
  have h4 := Complex.normSq_nonneg c
  rw [← h3] at h4
  norm_num [sign] at h4

variable [IsUnitaryFusion C]

variable (C) in
/-- All laws of a unitary module category but positivity hold for the signed copies. -/
theorem isProperModuleCategory : IsProperModuleCategory C (SignedCopies C) := by
  have h := isFiniteAbelian_and_isSemisimple C
  have := h.1
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := ℂ)
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  have : ActionLinear ℂ C (SignedCopies C) :=
    { add_actionHomLeft := fun f g X => MonoidalPreadditive.add_whiskerRight f g
      actionHomRight_add := fun c _ _ f g => MonoidalPreadditive.whiskerLeft_add (C := C) f g
      smul_actionHomLeft := fun r _ _ f X => MonoidalLinear.smul_whiskerRight r f X.1
      actionHomRight_smul := fun r c _ _ f => MonoidalLinear.whiskerLeft_smul (C := C) c r f }
  exact
    { toIsModuleCategory := isModuleCategory_of_isSemisimple ℂ C (SignedCopies C)
      finite_semisimple := h
      eq_zero_of_dagger_comp_self := fun {X Y} f hf => by
        change CategoryStruct.comp (obj := C) (sign X.2 Y.2 • dagger (C := C) f) f = 0 at hf
        rw [Linear.smul_comp, smul_eq_zero] at hf
        refine IsUnitaryFusion.eq_zero_of_dagger_comp_self (C := C) f
          (hf.resolve_left fun h1 => ?_)
        have h2 := sign_mul_sign X.2 Y.2 X.2
        rw [h1, zero_mul, sign_self] at h2
        exact zero_ne_one h2
      dagger_actionHom := fun {c c' X Y} f g => by
        change sign X.2 Y.2 • dagger (MonoidalCategory.tensorHom (C := C) f g) =
          MonoidalCategory.tensorHom (C := C) (dagger f) (sign X.2 Y.2 • dagger (C := C) g)
        rw [IsUnitaryFusion.dagger_tensorHom, tensorHom_def, tensorHom_def,
          MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
      dagger_actionAssocIso := fun c c' X => by
        change sign X.2 X.2 • dagger (α_ c c' X.1).hom = (α_ c c' X.1).inv
        rw [sign_self, one_smul, IsUnitaryFusion.dagger_associator]
      dagger_actionUnitIso := fun X => by
        change sign X.2 X.2 • dagger (λ_ X.1).hom = (λ_ X.1).inv
        rw [sign_self, one_smul, IsUnitaryFusion.dagger_leftUnitor] }

end SignedCopies

end FurtherNotions
