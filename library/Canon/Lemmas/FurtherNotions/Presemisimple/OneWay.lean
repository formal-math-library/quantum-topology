/-
A locally semisimple 2-category with simple objects in which a 1-morphism has no adjoint.
-/
import Canon.CategoryTheory.Bicategory.Linear.SimpleObject
import Canon.Lemmas.Bicategory.Presemisimple.ZeroCategory
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.CategoryTheory.Bicategory.DeloopVect
import Canon.Lemmas.FurtherNotions.Presemisimple.FullyFaithful
import Canon.Lemmas.FurtherNotions.Presemisimple.SemisimpleTransfer
import Canon.Lemmas.SatakeCategory.UnitExtension
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.SimpleUnit

/-!
# Representations and spaces, with no way back

The linear 2-category `OneWay` over the rational numbers has two objects, `group` and `point`.
The 1-morphisms from `group` to itself are the finite-dimensional representations of the group
`ℤˣ` with two elements, those from `group` to `point` and from `point` to itself are the
finite-dimensional vector spaces, on which representations act through their underlying spaces,
and those from `point` to `group` are zero.  Composition is the tensor product.

Both objects are simple and every 1-endomorphism of either of them has adjoints, but a nonzero
1-morphism from `group` to `point` has none, since only zero leads back.

To have one composition for all 1-morphisms, a 1-morphism is given by a representation
throughout, and the 2-morphisms into `point` are all linear maps, not only those that commute
with the action.

## Main results

* `FurtherNotions.OneWay.isSemisimpleCategory_hom`: the categories of 1-morphisms are semisimple.
* `FurtherNotions.OneWay.isSimpleObject`, `FurtherNotions.OneWay.simple_id`: both objects and
  their identities are simple.
* `FurtherNotions.OneWay.exists_adjunction`: 1-endomorphisms have adjoints.
* `FurtherNotions.OneWay.isEmpty_adjunction`: nonzero 1-morphisms from `group` to `point` have
  none.
-/

namespace FurtherNotions

open CategoryTheory Limits MonoidalCategory

/-- The objects of the 2-category of representations of a group with two elements and of vector
spaces in which no 1-morphism but zero leads back from the spaces to the representations. -/
inductive OneWay
  | group
  | point

namespace OneWay

/-- A 1-morphism is given by a representation of the group with two elements, which is zero when
the 1-morphism leads from `point` to `group`. -/
structure Hom (a b : OneWay) where
  /-- The representation. -/
  rep : FDRep ℚ ℤˣ
  /-- Only zero leads from `point` to `group`. -/
  isZero : a = point → b = group → IsZero rep

variable {a b c : OneWay}

/-- The 2-morphisms are the linear maps between the underlying spaces; those between
1-endomorphisms of `group` have to commute with the action of the group. -/
def cells (X Y : Hom a b) : Submodule ℚ (X.rep.V ⟶ Y.rep.V) where
  carrier := {f | a = group → b = group → ∀ u : ℤˣ,
    (Action.ρ X.rep u : End X.rep.V) ≫ f = f ≫ (Action.ρ Y.rep u : End Y.rep.V)}
  add_mem' hf hf' h h' u := by
    rw [Preadditive.comp_add, Preadditive.add_comp, hf h h' u, hf' h h' u]
  zero_mem' _ _ _ := by rw [comp_zero, zero_comp]
  smul_mem' c f hf h h' u := by rw [Linear.comp_smul, Linear.smul_comp, hf h h' u]

instance homCategory (a b : OneWay) : Category (Hom a b) where
  Hom X Y := cells X Y
  id X := ⟨𝟙 X.rep.V, fun _ _ _ => by rw [Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.1 ≫ g.1, fun h h' u => by
    rw [← Category.assoc, f.2 h h' u, Category.assoc, g.2 h h' u, Category.assoc]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The underlying space of a 1-morphism from `point` to `group` is zero. -/
theorem Hom.isZero_V (X : Hom point group) : IsZero X.rep.V :=
  (Action.forget (FGModuleCat ℚ) ℤˣ).map_isZero (X.isZero rfl rfl)

/-- The 1-endomorphism given by a representation. -/
abbrev ofRep (a : OneWay) (V : FDRep ℚ ℤˣ) : Hom a a :=
  ⟨V, fun h h' => by cases h; cases h'⟩

/-- The composite of two 1-morphisms is the tensor product of their representations. -/
def comp (X : Hom a b) (Y : Hom b c) : Hom a c where
  rep := X.rep ⊗ Y.rep
  isZero h h' := by
    subst h h'
    cases b with
    | group => exact (tensorRight Y.rep).map_isZero (X.isZero rfl rfl)
    | point => exact (tensorLeft X.rep).map_isZero (Y.isZero rfl rfl)

/-- Composition of a 2-morphism with a 1-morphism on the left. -/
def whiskerLeft (X : Hom a b) {Y Z : Hom b c} (f : Y ⟶ Z) : comp X Y ⟶ comp X Z :=
  ⟨X.rep.V ◁ f.1, fun h h' u => by
    subst h h'
    cases b with
    | group =>
      change ((Action.ρ X.rep u : End X.rep.V) ⊗ₘ (Action.ρ Y.rep u : End Y.rep.V)) ≫ _ =
        _ ≫ ((Action.ρ X.rep u : End X.rep.V) ⊗ₘ (Action.ρ Z.rep u : End Z.rep.V))
      rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, f.2 rfl rfl u,
        Category.comp_id, Category.id_comp]
    | point => exact ((tensorLeft X.rep.V).map_isZero Y.isZero_V).eq_of_src _ _⟩

/-- Composition of a 2-morphism with a 1-morphism on the right. -/
def whiskerRight {X Y : Hom a b} (f : X ⟶ Y) (Z : Hom b c) : comp X Z ⟶ comp Y Z :=
  ⟨f.1 ▷ Z.rep.V, fun h h' u => by
    subst h h'
    cases b with
    | group =>
      change ((Action.ρ X.rep u : End X.rep.V) ⊗ₘ (Action.ρ Z.rep u : End Z.rep.V)) ≫ _ =
        _ ≫ ((Action.ρ Y.rep u : End Y.rep.V) ⊗ₘ (Action.ρ Z.rep u : End Z.rep.V))
      rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, f.2 rfl rfl u,
        Category.comp_id, Category.id_comp]
    | point => exact ((tensorLeft X.rep.V).map_isZero Z.isZero_V).eq_of_src _ _⟩

/-- An isomorphism of the underlying spaces that commutes with the actions is an invertible
2-morphism. -/
def mkIso {X Y : Hom a b} (e : X.rep.V ≅ Y.rep.V)
    (h : ∀ u : ℤˣ, (Action.ρ X.rep u : End X.rep.V) ≫ e.hom =
      e.hom ≫ (Action.ρ Y.rep u : End Y.rep.V)) : X ≅ Y where
  hom := ⟨e.hom, fun _ _ => h⟩
  inv := ⟨e.inv, fun _ _ u => by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, e.hom_inv_id, Category.comp_id]⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

instance bicategory : Bicategory OneWay where
  Hom := Hom
  id a := ofRep a (𝟙_ _)
  comp X Y := comp X Y
  whiskerLeft X _ _ f := whiskerLeft X f
  whiskerRight f Z := whiskerRight f Z
  associator X Y Z := mkIso (α_ X.rep.V Y.rep.V Z.rep.V) fun u =>
    MonoidalCategory.associator_naturality (Action.ρ X.rep u : End X.rep.V)
      (Action.ρ Y.rep u : End Y.rep.V) (Action.ρ Z.rep u : End Z.rep.V)
  leftUnitor {a _} X := mkIso (X := comp (ofRep a (𝟙_ _)) X) (Y := X) (λ_ X.rep.V) fun u =>
    Eq.trans (congrArg (· ≫ (λ_ X.rep.V).hom)
      (id_tensorHom (𝟙_ (FGModuleCat ℚ)) (Action.ρ X.rep u : End X.rep.V)))
      (MonoidalCategory.leftUnitor_naturality (Action.ρ X.rep u : End X.rep.V))
  rightUnitor {_ b} X := mkIso (X := comp X (ofRep b (𝟙_ _))) (Y := X) (ρ_ X.rep.V) fun u =>
    Eq.trans (congrArg (· ≫ (ρ_ X.rep.V).hom)
      (tensorHom_id (Action.ρ X.rep u : End X.rep.V) (𝟙_ (FGModuleCat ℚ))))
      (MonoidalCategory.rightUnitor_naturality (Action.ρ X.rep u : End X.rep.V))
  whiskerLeft_id _ _ := Subtype.ext (MonoidalCategory.whiskerLeft_id _ _)
  whiskerLeft_comp _ _ _ _ _ _ := Subtype.ext (MonoidalCategory.whiskerLeft_comp _ _ _)
  id_whiskerLeft f := Subtype.ext (MonoidalCategory.id_whiskerLeft (Subtype.val f))
  comp_whiskerLeft X Y _ _ f := Subtype.ext
    (MonoidalCategory.tensor_whiskerLeft X.rep.V Y.rep.V (Subtype.val f))
  id_whiskerRight _ _ := Subtype.ext (MonoidalCategory.id_whiskerRight _ _)
  comp_whiskerRight _ _ _ := Subtype.ext (MonoidalCategory.comp_whiskerRight _ _ _)
  whiskerRight_id f := Subtype.ext (MonoidalCategory.whiskerRight_id (Subtype.val f))
  whiskerRight_comp f X Y := Subtype.ext
    (MonoidalCategory.whiskerRight_tensor (Subtype.val f) X.rep.V Y.rep.V)
  whisker_assoc X _ _ f Z := Subtype.ext
    (MonoidalCategory.whisker_assoc X.rep.V (Subtype.val f) Z.rep.V)
  whisker_exchange f g := Subtype.ext
    (MonoidalCategory.whisker_exchange (Subtype.val f) (Subtype.val g))
  pentagon W X Y Z := Subtype.ext
    (MonoidalCategory.pentagon W.rep.V X.rep.V Y.rep.V Z.rep.V)
  triangle X Y := Subtype.ext (MonoidalCategory.triangle X.rep.V Y.rep.V)

instance homPreadditive (a b : OneWay) : Preadditive (a ⟶ b) where
  homGroup X Y := inferInstanceAs (AddCommGroup (cells X Y))
  add_comp _ _ _ f f' g := Subtype.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)

instance homLinear (a b : OneWay) : Linear ℚ (a ⟶ b) where
  homModule X Y := inferInstanceAs (Module ℚ (cells X Y))
  smul_comp _ _ _ r f g := Subtype.ext (Linear.smul_comp _ _ _ r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (Linear.comp_smul _ _ _ f.1 r g.1)

instance locallyLinear : Bicategory.LocallyLinear ℚ OneWay where
  homFinite _ _ := ⟨fun X Y => inferInstanceAs (FiniteDimensional ℚ (cells X Y))⟩
  whiskerLeft_add _ _ _ f g := Subtype.ext (MonoidalPreadditive.whiskerLeft_add f.1 g.1)
  whiskerLeft_smul _ _ _ r f := Subtype.ext (MonoidalLinear.whiskerLeft_smul _ r f.1)
  add_whiskerRight f g _ := Subtype.ext (MonoidalPreadditive.add_whiskerRight f.1 g.1)
  smul_whiskerRight r f _ := Subtype.ext (MonoidalLinear.smul_whiskerRight r f.1 _)

/-! ### The categories of 1-morphisms -/

/-- The 1-endomorphisms of `group` are the representations. -/
def repFunctor : FDRep ℚ ℤˣ ⥤ (group ⟶ group) where
  obj V := ofRep group V
  map f := ⟨f.hom, fun _ _ u => f.comm u⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : repFunctor.Additive where
  map_add := rfl

instance : repFunctor.IsEquivalence where
  faithful := ⟨fun h => Action.Hom.ext (congrArg Subtype.val h)⟩
  full := ⟨fun f => ⟨⟨f.1, f.2 rfl rfl⟩, rfl⟩⟩
  essSurj := ⟨fun X => ⟨X.rep, ⟨Iso.refl _⟩⟩⟩

/-- The 1-morphisms to `point` are the vector spaces. -/
def spaceFunctor (a : OneWay) : FGModuleCat.{0} ℚ ⥤ (a ⟶ point) where
  obj V := ⟨Action.trivial ℤˣ V, fun _ h => by cases h⟩
  map f := ⟨f, fun _ h => by cases h⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (a : OneWay) : (spaceFunctor a).Additive where
  map_add := rfl

/-- A 1-morphism to `point` is isomorphic to its underlying space with the trivial action. -/
def spaceIso (X : a ⟶ point) : (spaceFunctor a).obj X.rep.V ≅ X where
  hom := ⟨𝟙 _, fun _ h => by cases h⟩
  inv := ⟨𝟙 _, fun _ h => by cases h⟩
  hom_inv_id := Subtype.ext (Category.id_comp _)
  inv_hom_id := Subtype.ext (Category.id_comp _)

instance (a : OneWay) : (spaceFunctor a).IsEquivalence where
  faithful := ⟨fun h => congrArg Subtype.val h⟩
  full := ⟨fun f => ⟨f.1, rfl⟩⟩
  essSurj := ⟨fun X => ⟨X.rep.V, ⟨spaceIso X⟩⟩⟩

/-- Every 1-morphism from `point` to `group` is zero. -/
theorem isZero_of_point_group (X : point ⟶ group) : IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (Subtype.ext (X.isZero_V.eq_of_src _ _))

/-- The order of the group with two elements is not zero in the rational numbers. -/
theorem neZero_card : NeZero (Nat.card ℤˣ : ℚ) := ⟨by simp⟩

/-- The categories of 1-morphisms are semisimple. -/
theorem isSemisimpleCategory_hom (a b : OneWay) : IsSemisimpleCategory (a ⟶ b) := by
  cases b with
  | point =>
    exact Presemisimple.isSemisimpleCategory_of_isEquivalence (spaceFunctor a)
      (FinSemisimpleLinCat.isFiniteSemisimpleCategory_fgModuleCat ℚ).toIsSemisimpleCategory
  | group =>
    cases a with
    | group =>
      have := neZero_card
      exact Presemisimple.isSemisimpleCategory_of_isEquivalence repFunctor
        (SatakeCategory.isSemisimpleCategory_of_projective
          (fun V => TensorCat.fdRep_hasFiniteLength V) fun V => inferInstance)
    | point =>
      obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := FDRep ℚ ℤˣ)
      have : Nonempty (point ⟶ group) := ⟨⟨Z, fun _ _ => hZ⟩⟩
      exact isSemisimpleCategory_of_forall_isZero isZero_of_point_group

/-- The identity 1-morphisms are simple: they are the trivial representation of dimension one and
the line. -/
theorem simple_id (a : OneWay) : Simple (𝟙 a) := by
  cases a with
  | group =>
    have := neZero_card
    have : TensorCat.IsFusion ℚ (FDRep ℚ ℤˣ) := TensorCat.fdRep_isFusion ℚ ℤˣ
    exact (BraidRep.simple_map_iff repFunctor (𝟙_ (FDRep ℚ ℤˣ))).2
      (TensorCat.IsFusion.simple_unit ℚ (FDRep ℚ ℤˣ))
  | point =>
    have : Simple ((spaceFunctor point).obj (𝟙 point : point ⟶ point).rep.V) :=
      (BraidRep.simple_map_iff (spaceFunctor point) (𝟙_ (FGModuleCat.{0} ℚ))).2
        (MonoidalSingleObj.simple_unit_fgModuleCat ℚ)
    exact Simple.of_iso (spaceIso (𝟙 point)).symm

/-! ### Adjoints -/

/-- Dual representations are adjoint 1-endomorphisms. -/
def adjunction (X Y : a ⟶ a) [ExactPairing X.rep Y.rep] : Bicategory.Adjunction X Y where
  unit := ⟨(η_ X.rep Y.rep).hom, fun _ _ u => (η_ X.rep Y.rep).comm u⟩
  counit := ⟨(ε_ X.rep Y.rep).hom, fun _ _ u => (ε_ X.rep Y.rep).comm u⟩
  left_triangle := by
    have h := congrArg Action.Hom.hom (ExactPairing.evaluation_coevaluation X.rep Y.rep)
    simp only [Bicategory.leftZigzag, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.refl_hom, Bicategory.whiskerRightIso_hom, Category.comp_id,
      Bicategory.id_whiskerRight]
    refine Subtype.ext ?_
    simp only [Action.comp_hom, Action.whiskerRight_hom, Action.whiskerLeft_hom,
      Action.associator_hom_hom, Action.leftUnitor_hom_hom, Action.rightUnitor_inv_hom] at h
    exact h
  right_triangle := by
    have h := congrArg Action.Hom.hom (ExactPairing.coevaluation_evaluation X.rep Y.rep)
    simp only [Bicategory.rightZigzag, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Category.id_comp, Bicategory.id_whiskerRight]
    refine Subtype.ext ?_
    simp only [Action.comp_hom, Action.whiskerRight_hom, Action.whiskerLeft_hom,
      Action.associator_inv_hom, Action.leftUnitor_inv_hom, Action.rightUnitor_hom_hom] at h
    exact h

/-- Every 1-endomorphism has a right adjoint and a left adjoint, given by dual
representations. -/
theorem exists_adjunction (X : a ⟶ a) :
    (∃ Y : a ⟶ a, Nonempty (Bicategory.Adjunction X Y)) ∧
      ∃ Y : a ⟶ a, Nonempty (Bicategory.Adjunction Y X) := by
  let : HasLeftDual X.rep := BraidedCategory.hasLeftDualOfHasRightDual
  have : ExactPairing X.rep (ofRep a (X.rep)ᘁ).rep :=
    inferInstanceAs (ExactPairing X.rep (X.rep)ᘁ)
  have : ExactPairing (ofRep a (ᘁ(X.rep))).rep X.rep :=
    inferInstanceAs (ExactPairing (ᘁ(X.rep)) X.rep)
  exact ⟨⟨ofRep a (X.rep)ᘁ, ⟨adjunction _ _⟩⟩, ⟨ofRep a (ᘁ(X.rep)), ⟨adjunction _ _⟩⟩⟩

/-- A 1-morphism from `group` to `point` that is not zero has no right adjoint: such an adjoint
leads back from `point` to `group`, so it is zero, and so is the unit of the adjunction. -/
theorem isEmpty_adjunction {f : group ⟶ point} (hf : ¬IsZero f) (g : point ⟶ group) :
    IsEmpty (Bicategory.Adjunction f g) := ⟨fun adj => hf ((IsZero.iff_id_eq_zero f).2 (by
  have hz : IsZero ((f ≫ g) ≫ f) := Bicategory.isZero_comp_of_isZero_left ℚ
    (Bicategory.isZero_comp_of_isZero_right ℚ f (isZero_of_point_group g)) f
  have h0 : Bicategory.leftZigzag adj.unit adj.counit = 0 := by
    rw [Bicategory.leftZigzag, bicategoricalComp,
      hz.eq_of_tgt (Bicategory.whiskerRight adj.unit f) 0, zero_comp]
  have h := adj.left_triangle
  rw [h0] at h
  rw [← (Bicategory.leftUnitor f).inv_hom_id, ← Category.comp_id (Bicategory.leftUnitor f).hom,
    ← (Bicategory.rightUnitor f).inv_hom_id, ← Category.assoc (Bicategory.leftUnitor f).hom, ← h,
    zero_comp, comp_zero]))⟩

/-- The line, as a 1-morphism from `group` to `point`, has no right adjoint. -/
theorem exists_forall_isEmpty_adjunction :
    ∃ f : group ⟶ point, ∀ g : point ⟶ group, IsEmpty (Bicategory.Adjunction f g) :=
  ⟨(spaceFunctor group).obj (𝟙_ _), isEmpty_adjunction fun h => by
    have := MonoidalSingleObj.simple_unit_fgModuleCat ℚ
    have := (BraidRep.simple_map_iff (spaceFunctor group) (𝟙_ (FGModuleCat.{0} ℚ))).2 this
    exact Simple.not_isZero _ h⟩

/-! ### The simple objects -/

/-- The sign representation, on the space of the trivial representation. -/
def sign : FDRep ℚ ℤˣ where
  V := (𝟙_ (FDRep ℚ ℤˣ)).V
  ρ := (Int.castRingHom (End (𝟙_ (FDRep ℚ ℤˣ)).V)).toMonoidHom.comp (Units.coeHom ℤ)

/-- A 1-morphism from `group` to `point` is not fully faithful: it does not tell the sign
representation from the trivial one. -/
theorem not_isFullyFaithful (f : group ⟶ point) : ¬Bicategory.IsFullyFaithful f := fun h => by
  obtain ⟨hfull, hfaith⟩ := h group
  let g : comp (𝟙 group : group ⟶ group) f ⟶ comp (ofRep group sign) f :=
    ⟨𝟙 ((𝟙_ (FDRep ℚ ℤˣ)).V ⊗ f.rep.V), fun _ h => by cases h⟩
  obtain ⟨φ, hφ⟩ := (Bicategory.postcomp group f).map_surjective g
  let U : FGModuleCat.{0} ℚ := (𝟙_ (FDRep ℚ ℤˣ)).V
  obtain ⟨ψ, hψ, hg⟩ : ∃ ψ : U ⟶ U, ψ = ψ ≫ (-𝟙 U) ∧ ψ ▷ f.rep.V = 𝟙 (U ⊗ f.rep.V) := by
    refine ⟨φ.1, ?_, congrArg Subtype.val hφ⟩
    have e : (Action.ρ sign (-1) : End sign.V) = -𝟙 U := by
      change ((((-1 : ℤˣ) : ℤ) : End U)) = _
      rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      rfl
    exact (Category.id_comp (X := U) (Y := U) φ.1).symm.trans
      ((φ.2 rfl rfl (-1)).trans (congrArg (φ.1 ≫ ·) e))
  have : IsAddTorsionFree (U ⟶ U) := .of_module_rat _
  rw [Preadditive.comp_neg, Category.comp_id, self_eq_neg] at hψ
  rw [hψ, MonoidalPreadditive.zero_whiskerRight] at hg
  have := simple_id group
  exact id_nonzero (𝟙 group) ((Bicategory.postcomp group f).map_injective
    (Subtype.ext (((IsZero.iff_id_eq_zero _).2 hg.symm).eq_of_src _ _)))

/-- A 1-morphism from `point` to `group`, which is zero, is not fully faithful. -/
theorem not_isFullyFaithful_point (f : point ⟶ group) : ¬Bicategory.IsFullyFaithful f :=
  fun h => by
    obtain ⟨-, hfaith⟩ := h point
    have := simple_id point
    exact id_nonzero (𝟙 point) ((Bicategory.postcomp point f).map_injective
      ((isZero_of_point_group _).eq_of_src _ _))

/-- A fully faithful 1-endomorphism is an equivalence: the unit of the adjunction with its dual is
invertible, and the tensor product is commutative. -/
theorem isEquivalence_of_isFullyFaithful (f : a ⟶ a) (h : Bicategory.IsFullyFaithful f) :
    Bicategory.IsEquivalence f := by
  obtain ⟨hfull, hfaith⟩ := h a
  obtain ⟨g, ⟨adj⟩⟩ := (exists_adjunction f).1
  have := Presemisimple.isIso_unit adj
  exact ⟨g, ⟨asIso adj.unit⟩, ⟨mkIso (X := comp g f) (Y := comp f g)
    ((Action.forget _ _).mapIso (β_ g.rep f.rep)) (fun u => (β_ g.rep f.rep).hom.comm u) ≪≫
      (asIso adj.unit).symm⟩⟩

/-- Both objects are simple. -/
theorem isSimpleObject [Bicategory.LocallyPointed OneWay] (a : OneWay) :
    Bicategory.IsSimpleObject ℚ a := by
  have := simple_id a
  refine ⟨fun h => Simple.not_isZero (𝟙 a) ((Bicategory.isZeroObject_iff_isZero_id ℚ a).1 h),
    fun b f hf => Or.inr ?_⟩
  cases a <;> cases b
  · exact isEquivalence_of_isFullyFaithful f hf
  · exact absurd hf (not_isFullyFaithful_point f)
  · exact absurd hf (not_isFullyFaithful f)
  · exact isEquivalence_of_isFullyFaithful f hf

end OneWay

end FurtherNotions
