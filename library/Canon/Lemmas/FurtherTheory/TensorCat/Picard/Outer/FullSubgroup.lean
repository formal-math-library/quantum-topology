/-
Full 2-subgroups of the Brauer–Picard 2-group and their categorical groups.
-/
import Canon.Lemmas.TensorCat.Picard.Presentation

/-!
# Full 2-subgroups of the Brauer–Picard 2-group

A class of invertible bimodule categories that holds `C`, products and inverses is the class of
objects of a full 2-subgroup: all equivalences and all products between its members belong to it.

* `FurtherTheory.OuterTwist.IsFullSubgroup p`: the closure conditions.
* `FurtherTheory.OuterTwist.fullClass hp`: the 2-subgroup.
* `FurtherTheory.OuterTwist.fullPresentation hp`: its categorical group.
-/

noncomputable section

namespace FurtherTheory.OuterTwist

open CategoryTheory MonoidalCategory TensorCat EquivClassCat

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- The class `p` of invertible bimodule categories holds `C`, products and inverses. -/
structure IsFullSubgroup (p : FinBimodCat k C C → Prop) : Prop where
  /-- Its members are invertible. -/
  isInvertible {M : FinBimodCat k C C} : p M → M.IsInvertible
  /-- The bimodule category `C` is a member. -/
  regular : p (FinBimodCat.regular C)
  /-- Products of members are members. -/
  product {M N P : FinBimodCat k C C} : p M → p N → FinBimodCat.Composite M N P → p P
  /-- Inverses of members are members. -/
  inverse {M N : FinBimodCat k C C} : p M → FinBimodCat.Composite M N (FinBimodCat.regular C) →
    FinBimodCat.Composite N M (FinBimodCat.regular C) → p N

variable {p : FinBimodCat k C C → Prop} (hp : IsFullSubgroup p)

/-- The full 2-subgroup with the members of `p` as objects. -/
def fullClass : BimodClass k C where
  Obj := { M : FinBimodCat k C C // p M }
  toBimod := Subtype.val
  unit := ⟨FinBimodCat.regular C, hp.regular⟩
  unit_isEquivalent :=
    ⟨𝟙 (FinBimodCat.regular C), inferInstanceAs (𝟭 C.carrier).IsEquivalence⟩
  IsHom F := F.toFunctor.IsEquivalence
  isEquivalence_of_isHom h := h
  isHom_id M := inferInstanceAs (𝟭 M.1.carrier).IsEquivalence
  isHom_comp {_ _ _ F F'} hF hF' := @Functor.isEquivalence_trans _ _ _ _ _ _ F.toFunctor
    F'.toFunctor hF hF'
  isHom_of_iso e h := @Functor.isEquivalence_of_iso _ _ _ _ _ _ (FinBimodCat.toFunctorIso e) h
  isHom_inverse {_ _ F _} _ η₁ η₂ := Functor.IsEquivalence.mk' F.toFunctor
    (FinBimodCat.toFunctorIso η₂).symm (FinBimodCat.toFunctorIso η₁)
  IsComposite _ := True
  exists_isComposite M N :=
    let c := EquivClassCat.prod ⟨M.1⟩ ⟨N.1⟩
    ⟨⟨_, hp.product M.2 N.2 c⟩, c, trivial⟩
  exists_inverse_obj M := by
    obtain ⟨N, ⟨c⟩, ⟨c'⟩⟩ := hp.isInvertible M.2
    exact ⟨⟨N, hp.inverse M.2 c c'⟩, c, c', trivial, trivial⟩
  exists_leftUnit M := ⟨FinBimodCat.Composite.leftUnit M.1, trivial⟩
  exists_rightUnit M := ⟨FinBimodCat.Composite.rightUnit M.1, trivial⟩
  isComposite_postcomp _ _ := trivial
  isHom_of_isInduced {_ _ _ _ _ _ c c' F G _} _ _ hF hG h := by
    obtain ⟨K, hK, hKe⟩ := c.exists_isInduced_isEquivalence c' F G hF hG
    obtain ⟨e⟩ := FinBimodCat.Composite.IsInduced.iso_of_iso hK h (Iso.refl F) (Iso.refl G)
    exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ (FinBimodCat.toFunctorIso e) hKe
  isHom_of_isAssociator _ _ _ _ h := h.isEquivalence

/-- The members of `p` among the classes. -/
def fullProperty (_hp : IsFullSubgroup p) : ObjectProperty (EquivClassCat C C) := fun M => p M.as

/-- The members hold the unit and products. -/
instance : (fullProperty hp).IsMonoidal where
  prop_unit := hp.regular
  prop_tensor M N hM hN := hp.product hM hN (prod M N)

/-- The members form a categorical group. -/
instance : IsCategoricalGroup (fullProperty hp).FullSubcategory where
  all_isIso f := isIso_of_reflects_iso f (fullProperty hp).ι
  isUnit_skeleton x := by
    obtain ⟨X, rfl⟩ : ∃ X, toSkeleton X = x := _root_.Quotient.exists_rep x
    obtain ⟨N, ⟨c⟩, ⟨c'⟩⟩ := hp.isInvertible X.property
    let Y : (fullProperty hp).FullSubcategory := ⟨⟨N⟩, hp.inverse X.property c c'⟩
    obtain ⟨e⟩ :=
      nonempty_iso_of_composite (N := Y.obj) (L := 𝟙_ (EquivClassCat C C)) c
    obtain ⟨e'⟩ := nonempty_iso_of_composite (M := Y.obj) (N := X.obj)
      (L := 𝟙_ (EquivClassCat C C)) c'
    refine isUnit_iff_exists.2 ⟨toSkeleton Y, ?_, ?_⟩
    · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact _root_.Quotient.sound ⟨(fullProperty hp).isoMk e⟩
    · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact _root_.Quotient.sound ⟨(fullProperty hp).isoMk e'⟩

/-- The categorical group of a full 2-subgroup: its objects with the classes of equivalences. -/
def fullPresentation : (fullClass hp).GroupPresentation (fullProperty hp).FullSubcategory where
  isCategoricalGroup := inferInstance
  obj X := ⟨X.obj.as, X.property⟩
  map f := rep f.hom
  map_isEquiv f := ⟨Class.rep_isEquivalence f.hom, Class.rep_isEquivalence f.hom⟩
  map_id X := rep_id X.obj
  map_comp f g := rep_comp f.hom g.hom
  map_injective h := ObjectProperty.hom_ext _ (EquivClassCat.hom_ext h)
  map_surjective F hF := ⟨ObjectProperty.homMk (homMk F hF.2), rep_homMk F hF.2⟩
  exists_obj M := ⟨⟨⟨M.1⟩, M.2⟩, 𝟙 M.1, (fullClass hp).isHom_id M,
    inferInstanceAs (𝟭 M.1.carrier).IsEquivalence⟩
  exists_unit := ⟨𝟙 _, (fullClass hp).isHom_id _,
    inferInstanceAs (𝟭 C.carrier).IsEquivalence⟩
  tensor X Y := prod X.obj Y.obj
  tensor_isComposite _ _ := trivial
  map_tensor f g := isInduced_rep_tensorHom f.hom g.hom
  map_associator X Y Z := isAssociator_rep_associator X.obj Y.obj Z.obj
  exists_unitor := FinBimodCat.Composite.exists_unitor_equivalence
    (prod (𝟙_ (EquivClassCat C C)) (𝟙_ (EquivClassCat C C))) _ (Class.rep_isEquivalence _)
    (𝟙 (FinBimodCat.regular C)) (inferInstanceAs (𝟭 C.carrier).IsEquivalence)

end FurtherTheory.OuterTwist
