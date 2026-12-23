import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit.UnitFactor
import Canon.HigherFusion.FusionTwo.HalfBraiding

/-!
# Tensoring with an invertible object

In a monoidal 2-category, tensoring with an invertible object is an equivalence on every category
of 1-morphisms.

## Main results

* `FurtherProofs.EmergentFermions.isEquivalence_tensorRightBy`,
  `FurtherProofs.EmergentFermions.isEquivalence_tensorLeftBy`
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

/-- Of two homomorphisms joined by natural squares over equivalences the first is an equivalence on
a category of 1-cells if the second is. -/
theorem isEquivalence_mapFunctor_of_squares_to {A : Type u} [Bicategory.{w, v} A] {B : Type u₁}
    [Bicategory.{w₁, v₁} B] {T T₀ : A ⥤ᵖ B} {a b : A} {p : T.obj a ⟶ T₀.obj a}
    {q : T.obj b ⟶ T₀.obj b} (hp : IsEquivalence p) (hq : IsEquivalence q)
    (n : ∀ f : a ⟶ b, T.map f ≫ q ≅ p ≫ T₀.map f)
    (hn : ∀ {f g : a ⟶ b} (η : f ⟶ g), LegsComm (n f) (n g) (T.map₂ η) (T₀.map₂ η))
    [(T₀.mapFunctor a b).IsEquivalence] : (T.mapFunctor a b).IsEquivalence := by
  obtain ⟨p', ⟨η⟩, ⟨ε⟩⟩ := hp
  obtain ⟨q', ⟨η'⟩, ⟨ε'⟩⟩ := hq
  have hp : (precomp (T₀.obj b) p).IsEquivalence :=
    ((Equivalence.mkOfAdjointifyCounit η ε).precompEquivalence _).isEquivalence_functor
  have hq : (postcomp (T.obj a) q).IsEquivalence :=
    ((Equivalence.mkOfAdjointifyCounit η' ε').postcompEquivalence _).isEquivalence_functor
  have i : T₀.mapFunctor a b ⋙ precomp (T₀.obj b) p ≅ T.mapFunctor a b ⋙ postcomp (T.obj a) q :=
    (NatIso.ofComponents n hn).symm
  have := Functor.isEquivalence_of_iso i
  exact Functor.isEquivalence_of_comp_right _ (postcomp (T.obj a) q)

variable {M : Type u} [Bicategory.{w, v} M] (C : MonoidalBicategory M)

/-- The associator is an equivalence. -/
theorem isEquivalence_assocApp (x y z : M) : IsEquivalence (C.assocApp x y z) :=
  ⟨C.assocInvApp x y z, ⟨C.assocUnitIso x y z⟩, ⟨C.assocCounitIso x y z⟩⟩

variable {x y : M}

/-- Tensoring on the right with an object and then with a right inverse of it is an equivalence on
categories of 1-morphisms. -/
theorem isEquivalence_tensorRightBy_comp (h : Equivalent M C.tensorUnit.unit (C.tensorObj x y))
    (a b : M) : ((tensorRightBy C.toTensorAssociator x).mapFunctor a b ⋙
      (tensorRightBy C.toTensorAssociator y).mapFunctor (C.tensorObj a x)
        (C.tensorObj b x)).IsEquivalence := by
  obtain ⟨z, hz⟩ := h
  have := C.tensorUnit.isEquivalence_tensorRight hz a b
  exact isEquivalence_mapFunctor_of_squares_to
    (T := (tensorRightBy C.toTensorAssociator x).comp (tensorRightBy C.toTensorAssociator y))
    (T₀ := tensorRightBy C.toTensorAssociator (C.tensorObj x y))
    (isEquivalence_assocApp C a x y) (isEquivalence_assocApp C b x y)
    (fun f => C.assocNat f (𝟙 x) (𝟙 y) ≪≫
      whiskerLeftIso _ (C.tensorHomIso (Iso.refl f) (C.tensorIdIso x y)))
    fun {f g} η => by
      have h := C.assocNat_legsComm η (𝟙 (𝟙 x)) (𝟙 (𝟙 y))
      have e : C.tensor.map₂ (η ×ₘ C.tensor.map₂ (𝟙 (𝟙 x) ×ₘ 𝟙 (𝟙 y))) ≫
          C.tensor.map₂ (𝟙 g ×ₘ (C.tensorIdIso x y).hom) =
          C.tensor.map₂ (𝟙 f ×ₘ (C.tensorIdIso x y).hom) ≫
            (tensorRightBy C.toTensorAssociator (C.tensorObj x y)).map₂ η := by
        refine (C.tensor.map₂_comp _ _).symm.trans (Eq.trans ?_ (C.tensor.map₂_comp _ _))
        refine congrArg C.tensor.map₂ (Prod.ext ?_ ?_)
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · refine Eq.trans ?_ (Category.comp_id _).symm
          exact (congrArg (· ≫ (C.tensorIdIso x y).hom) (C.tensor.map₂_id _)).trans
            (Category.id_comp _)
      have h' : C.tensor.map₂ (C.tensor.map₂ (η ×ₘ 𝟙 (𝟙 x)) ×ₘ 𝟙 (𝟙 y)) ▷ C.assocApp b x y ≫
          (C.assocNat g (𝟙 x) (𝟙 y)).hom = (C.assocNat f (𝟙 x) (𝟙 y)).hom ≫
            C.assocApp a x y ◁ C.tensor.map₂ (η ×ₘ C.tensor.map₂ (𝟙 (𝟙 x) ×ₘ 𝟙 (𝟙 y))) := h
      show C.tensor.map₂ (C.tensor.map₂ (η ×ₘ 𝟙 (𝟙 x)) ×ₘ 𝟙 (𝟙 y)) ▷ C.assocApp b x y ≫
          (C.assocNat g (𝟙 x) (𝟙 y)).hom ≫
            C.assocApp a x y ◁ C.tensor.map₂ (𝟙 g ×ₘ (C.tensorIdIso x y).hom) =
        ((C.assocNat f (𝟙 x) (𝟙 y)).hom ≫
          C.assocApp a x y ◁ C.tensor.map₂ (𝟙 f ×ₘ (C.tensorIdIso x y).hom)) ≫
            C.assocApp a x y ◁
              (tensorRightBy C.toTensorAssociator (C.tensorObj x y)).map₂ η
      rw [reassoc_of% h', Category.assoc]
      exact congrArg ((C.assocNat f (𝟙 x) (𝟙 y)).hom ≫ ·)
        ((Bicategory.whiskerLeft_comp _ _ _).symm.trans
          ((congrArg (C.assocApp a x y ◁ ·) e).trans (Bicategory.whiskerLeft_comp _ _ _)))

/-- Tensoring on the left with an object and then with a left inverse of it is an equivalence on
categories of 1-morphisms. -/
theorem isEquivalence_tensorLeftBy_comp (h : Equivalent M C.tensorUnit.unit (C.tensorObj y x))
    (a b : M) : ((tensorLeftBy C.toTensorAssociator x).mapFunctor a b ⋙
      (tensorLeftBy C.toTensorAssociator y).mapFunctor (C.tensorObj x a)
        (C.tensorObj x b)).IsEquivalence := by
  obtain ⟨z, hz⟩ := h
  have := C.tensorUnit.isEquivalence_tensorLeft hz a b
  exact isEquivalence_mapFunctor_of_squares
    (T₀ := tensorLeftBy C.toTensorAssociator (C.tensorObj y x))
    (T := (tensorLeftBy C.toTensorAssociator x).comp (tensorLeftBy C.toTensorAssociator y))
    (isEquivalence_assocApp C y x a) (isEquivalence_assocApp C y x b)
    (fun f => whiskerRightIso (C.tensorHomIso (C.tensorIdIso y x).symm (Iso.refl f)) _ ≪≫
      C.assocNat (𝟙 y) (𝟙 x) f)
    fun {f g} η => by
      have h := C.assocNat_legsComm (𝟙 (𝟙 y)) (𝟙 (𝟙 x)) η
      have e : (tensorLeftBy C.toTensorAssociator (C.tensorObj y x)).map₂ η ≫
          C.tensor.map₂ ((C.tensorIdIso y x).inv ×ₘ 𝟙 g) =
          C.tensor.map₂ ((C.tensorIdIso y x).inv ×ₘ 𝟙 f) ≫
            C.tensor.map₂ (C.tensor.map₂ (𝟙 (𝟙 y) ×ₘ 𝟙 (𝟙 x)) ×ₘ η) := by
        refine (C.tensor.map₂_comp _ _).symm.trans (Eq.trans ?_ (C.tensor.map₂_comp _ _))
        refine congrArg C.tensor.map₂ (Prod.ext ?_ ?_)
        · refine (Category.id_comp _).trans (Eq.symm ?_)
          exact (congrArg ((C.tensorIdIso y x).inv ≫ ·) (C.tensor.map₂_id _)).trans
            (Category.comp_id _)
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
      have h' : C.tensor.map₂ (C.tensor.map₂ (𝟙 (𝟙 y) ×ₘ 𝟙 (𝟙 x)) ×ₘ η) ▷ C.assocApp y x b ≫
          (C.assocNat (𝟙 y) (𝟙 x) g).hom = (C.assocNat (𝟙 y) (𝟙 x) f).hom ≫
            C.assocApp y x a ◁ C.tensor.map₂ (𝟙 (𝟙 y) ×ₘ C.tensor.map₂ (𝟙 (𝟙 x) ×ₘ η)) := h
      show (tensorLeftBy C.toTensorAssociator (C.tensorObj y x)).map₂ η ▷ C.assocApp y x b ≫
          C.tensor.map₂ ((C.tensorIdIso y x).inv ×ₘ 𝟙 g) ▷ C.assocApp y x b ≫
            (C.assocNat (𝟙 y) (𝟙 x) g).hom =
        (C.tensor.map₂ ((C.tensorIdIso y x).inv ×ₘ 𝟙 f) ▷ C.assocApp y x b ≫
          (C.assocNat (𝟙 y) (𝟙 x) f).hom) ≫
            C.assocApp y x a ◁ C.tensor.map₂ (𝟙 (𝟙 y) ×ₘ C.tensor.map₂ (𝟙 (𝟙 x) ×ₘ η))
      rw [Category.assoc, ← h', ← Category.assoc]
      refine (Category.assoc _ _ _).symm.trans ?_
      exact congrArg (· ≫ (C.assocNat (𝟙 y) (𝟙 x) g).hom)
        ((Bicategory.comp_whiskerRight _ _ _).symm.trans
          ((congrArg (· ▷ C.assocApp y x b) e).trans (Bicategory.comp_whiskerRight _ _ _)))

variable (h : Equivalent M C.tensorUnit.unit (C.tensorObj x y))
  (h' : Equivalent M C.tensorUnit.unit (C.tensorObj y x))

include h h'

/-- Tensoring on the right with an invertible object is an equivalence on every category of
1-morphisms. -/
theorem isEquivalence_tensorRightBy (a b : M) :
    ((tensorRightBy C.toTensorAssociator x).mapFunctor a b).IsEquivalence :=
  Functor.isEquivalence_of_comp_comp (h₁ := isEquivalence_tensorRightBy_comp C h a b)
    (h₂ := isEquivalence_tensorRightBy_comp C h' (C.tensorObj a x) (C.tensorObj b x)) _ _ _

/-- Tensoring on the left with an invertible object is an equivalence on every category of
1-morphisms. -/
theorem isEquivalence_tensorLeftBy (a b : M) :
    ((tensorLeftBy C.toTensorAssociator x).mapFunctor a b).IsEquivalence :=
  Functor.isEquivalence_of_comp_comp (h₁ := isEquivalence_tensorLeftBy_comp C h' a b)
    (h₂ := isEquivalence_tensorLeftBy_comp C h (C.tensorObj x a) (C.tensorObj x b)) _ _ _

end FurtherProofs.EmergentFermions
