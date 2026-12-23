/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndCentralMonoidal

/-!
# The centres of the two acting categories and the endofunctors of a bimodule category

Let `M` be a finite bimodule category from `A` to `B`. The centre of `A` acts on `M` by the bimodule
functors `a ⊙ₗ -`, and the centre of `B` by `- ⊙ᵣ z`. The functors
`TensorCat.FinBimodCat.Composite.leftCentral` and `TensorCat.FinBimodCat.Composite.rightCentral`
are obtained from the action `m ↦ (a ⊙ₗ m) ⊙ᵣ z` of both centres at once, so that they carry a unit
on the other side. Removing this unit is a monoidal natural isomorphism to
`TensorCat.FinBimodCat.leftCentreFunctor` and `TensorCat.FinBimodCat.rightCentreFunctor`, each
followed by the functor that forgets the half-braidings.

## Main results

* `Published.Links.CentralFactors.exists_leftCentral_iso`: the action of the centre on the left.
* `Published.Links.CentralFactors.exists_rightCentral_iso`: the action of the centre on the right.
-/

noncomputable section

namespace Published.Links.CentralFactors

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat
open Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction

universe w v

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, v, v} k} (M : FinBimodCat k A B)

attribute [local instance] sectLUnitMonoidal sectRUnitMonoidal

section Left

/-- The functor `a ↦ a ⊙ₗ -` from the centre of `A` to the centre of the bimodule endofunctors, for
the order of composition in which `F ⊗ G` is `F` after `G`. -/
def leftFactor : DrinfeldCenter A.carrier ⥤ DrinfeldCenter M.endCat :=
  M.leftCentreFunctor ⋙ DrinfeldCenter.toMonoidalOpposite M.oppositeEndCat

/-- The monoidal structure of `a ↦ a ⊙ₗ -`. -/
instance : (leftFactor M).Monoidal :=
  inferInstanceAs
    (M.leftCentreFunctor ⋙ DrinfeldCenter.toMonoidalOpposite M.oppositeEndCat).Monoidal

/-- The unit constraint of `a ↦ a ⊙ₗ -` is that of the action. -/
theorem ε_leftFactor_app (m : M.carrier) :
    ((endCat.toHom M).map (ε (leftFactor M ⋙ DrinfeldCenter.forget M.endCat))).1.app m =
      (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).inv :=
  (Category.id_comp _).trans (Category.id_comp _)

/-- The tensorator of `a ↦ a ⊙ₗ -` is the associator of the action. -/
theorem μ_leftFactor_app (a a' : Center A.carrier) (m : M.carrier) :
    ((endCat.toHom M).map (μ (leftFactor M ⋙ DrinfeldCenter.forget M.endCat) a a')).1.app m =
      (αₗ a.1 a'.1 m).inv := by
  let Φ : DrinfeldCenter M.oppositeEndCat ⥤ M.carrier :=
    DrinfeldCenter.forget M.oppositeEndCat ⋙ oppositeEndCat.toHom M ⋙
      { obj := fun F => F.toFunctor.obj m, map := fun η => η.1.app m }
  refine (Category.id_comp _).trans ((congrArg (· ≫ _) (Category.id_comp _)).trans ?_)
  refine (Iso.inv_comp_eq (Φ.mapIso
    (β_ (M.leftCentreFunctor.obj a) (M.leftCentreFunctor.obj a')))).2 ?_
  change (αₗ a'.1 a.1 m).inv ≫ (a'.2.β a.1).hom ⊵ₗ m =
    ((αₗ a'.1 a.1 m).inv ≫ (a'.2.β a.1).hom ⊵ₗ m ≫ (αₗ a.1 a'.1 m).hom) ≫ (αₗ a.1 a'.1 m).inv
  simp

/-- The unit constraint of `TensorCat.FinBimodCat.Composite.leftCentral`, componentwise. -/
theorem ε_leftCentral_app (m : M.carrier) :
    ((endCat.toHom M).map (ε (Composite.leftCentral M))).1.app m =
      (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).inv ≫ (ρᵣ (𝟙_ A.carrier ⊙ₗ m : M.carrier)).inv := by
  have h (x : A.carrier) (m : M.carrier) (d : B.carrier) :
      (𝟙 x ⊵ₗ m) ⊵ᵣ d ≫ (x ⊙ₗ m : M.carrier) ⊴ᵣ 𝟙 d = 𝟙 _ := by simp
  change 𝟙 _ ≫ ((endCat.toHom M).map ((DrinfeldCenter.forget M.endCat).map
      (ε M.endCentreFunctor ≫ M.endCentreFunctor.map (X := 𝟙_ _) (Y := 𝟙_ _) (Prod.mkHom
        (𝟙 (𝟙_ (DrinfeldCenter A.carrier))) (𝟙 (𝟙_ (DrinfeldCenter B.carrier))))))).1.app m = _
  exact (Category.id_comp _).trans ((congrArg₂ (· ≫ ·) (ε_endCentreFunctor_app ..)
    ((endCentreFunctor_map_app ..).trans (h _ _ _))).trans (Category.comp_id _))

/-- The tensorator of `TensorCat.FinBimodCat.Composite.leftCentral`, componentwise. -/
theorem μ_leftCentral_app (a a' : DrinfeldCenter A.carrier) (m : M.carrier) :
    ((endCat.toHom M).map (μ (Composite.leftCentral M) a a')).1.app m =
      ((BimoduleCategory.middleAssocIso a.1 (a'.1 ⊙ₗ m : M.carrier) (𝟙_ B.carrier)).inv ⊵ᵣ
          𝟙_ B.carrier ≫
        ((αₗ a.1 a'.1 m).inv ⊵ᵣ 𝟙_ B.carrier) ⊵ᵣ 𝟙_ B.carrier ≫
          (αᵣ ((a.1 ⊗ a'.1) ⊙ₗ m : M.carrier) (𝟙_ B.carrier) (𝟙_ B.carrier)).inv ≫
            ((a.1 ⊗ a'.1) ⊙ₗ m : M.carrier) ⊴ᵣ
              ((ρ_ (𝟙_ B.carrier)).hom ≫ (λ_ (𝟙_ B.carrier)).inv)) ≫
        ((a.1 ⊗ a'.1) ⊙ₗ m : M.carrier) ⊴ᵣ (λ_ (𝟙_ B.carrier)).hom := by
  have h {x : A.carrier} (m : M.carrier) (d : B.carrier) {r : M.carrier}
      (g : (x ⊙ₗ m : M.carrier) ⊙ᵣ d ⟶ r) : (𝟙 x ⊵ₗ m) ⊵ᵣ d ≫ g = g := by simp
  change 𝟙 _ ≫ ((endCat.toHom M).map ((DrinfeldCenter.forget M.endCat).map
      (μ M.endCentreFunctor (a, 𝟙_ _) (a', 𝟙_ _) ≫ M.endCentreFunctor.map
        (Prod.mkHom (𝟙 (a ⊗ a')) (λ_ (𝟙_ (DrinfeldCenter B.carrier))).hom)))).1.app m = _
  exact (Category.id_comp _).trans (congrArg₂ (· ≫ ·) (μ_endCentreFunctor_app ..)
    ((endCentreFunctor_map_app ..).trans (h _ _ _)))

/-- The unit on the right can be removed before or after two left translations are composed. -/
theorem leftTensorator_comp_unitor (x x' : A.carrier) (m : M.carrier) :
    ((BimoduleCategory.middleAssocIso x (x' ⊙ₗ m : M.carrier) (𝟙_ B.carrier)).inv ⊵ᵣ
          𝟙_ B.carrier ≫
        ((αₗ x x' m).inv ⊵ᵣ 𝟙_ B.carrier) ⊵ᵣ 𝟙_ B.carrier ≫
          (αᵣ ((x ⊗ x') ⊙ₗ m : M.carrier) (𝟙_ B.carrier) (𝟙_ B.carrier)).inv ≫
            ((x ⊗ x') ⊙ₗ m : M.carrier) ⊴ᵣ ((ρ_ (𝟙_ B.carrier)).hom ≫ (λ_ (𝟙_ B.carrier)).inv)) ≫
        ((x ⊗ x') ⊙ₗ m : M.carrier) ⊴ᵣ (λ_ (𝟙_ B.carrier)).hom ≫
          (ρᵣ ((x ⊗ x') ⊙ₗ m : M.carrier)).hom =
      (x ⊴ₗ (ρᵣ (x' ⊙ₗ m : M.carrier)).hom) ⊵ᵣ 𝟙_ B.carrier ≫
        (ρᵣ (x ⊙ₗ (x' ⊙ₗ m) : M.carrier)).hom ≫ (αₗ x x' m).inv := by
  have h : (BimoduleCategory.middleAssocIso x (x' ⊙ₗ m : M.carrier) (𝟙_ B.carrier)).inv ≫
      (ρᵣ (x ⊙ₗ (x' ⊙ₗ m) : M.carrier)).hom = x ⊴ₗ (ρᵣ (x' ⊙ₗ m : M.carrier)).hom := by
    rw [Iso.inv_comp_eq, BimoduleCategory.triangle_right]
  have hy (y : M.carrier) : y ⊴ᵣ (λ_ (𝟙_ B.carrier)).inv ≫
      (αᵣ y (𝟙_ B.carrier) (𝟙_ B.carrier)).hom ≫ (ρᵣ (y ⊙ᵣ 𝟙_ B.carrier)).hom = 𝟙 _ := by
    rw [← MonoidalRightAction.actionHom_rightUnitor, ← MonoidalRightAction.actionHomRight_comp]
    simp [unitors_inv_equal]
  rw [← h]
  simp [unitors_equal, reassoc_of% hy]

/-- Removing the unit on the right of a left translation. -/
def leftUnitIso (a : Center A.carrier) :
    M.actCenterObj a ≫ M.actCenterRightObj (𝟙_ (Center B.carrier)) ≅ M.actCenterObj a :=
  (Bicategory.whiskerLeftIso (M.actCenterObj a) M.actCenterRightUnitIso).symm ≪≫
    Bicategory.rightUnitor (M.actCenterObj a)

/-- The unit on the right is removed by the unitor of the action. -/
theorem leftUnitIso_app (a : Center A.carrier) (m : M.carrier) :
    (leftUnitIso M a).hom.1.app m =
      (ρᵣ (a.1 ⊙ₗ m : M.carrier) : (a.1 ⊙ₗ m : M.carrier) ⊙ᵣ 𝟙_ B.carrier ≅ _).hom :=
  Category.comp_id (ρᵣ (a.1 ⊙ₗ m : M.carrier) : (a.1 ⊙ₗ m : M.carrier) ⊙ᵣ 𝟙_ B.carrier ≅ _).hom

/-- Removing the unit is natural. -/
theorem leftUnitIso_natural {a a' : Center A.carrier} (f : a ⟶ a') :
    (endCat.toHom M).map ((Composite.leftCentral M).map f) ≫ (leftUnitIso M a').hom =
      (leftUnitIso M a).hom ≫ M.actCenterMap f := BimoduleFunctor.hom_ext <| by
  have h {x y : M.carrier} (g : x ⟶ y) :
      (g ⊵ᵣ 𝟙_ B.carrier ≫ y ⊴ᵣ 𝟙 (𝟙_ B.carrier)) ≫ (ρᵣ y).hom = (ρᵣ x).hom ≫ g := by simp
  ext m
  exact (congrArg₂ (· ≫ ·) (endCentreFunctor_map_app ..) (leftUnitIso_app M a' m)).trans
    ((h (f.f ⊵ₗ m)).trans (congrArg (· ≫ _) (leftUnitIso_app M a m)).symm)

/-- The functor `TensorCat.FinBimodCat.Composite.leftCentral`, which sends a central object `a` to
`m ↦ (a ⊙ₗ m) ⊙ᵣ 𝟙`, is isomorphic to the functor `TensorCat.FinBimodCat.leftCentreFunctor`, which
sends `a` to `m ↦ a ⊙ₗ m`, followed by the functor that forgets the half-braidings: the unitors of
the right action are a monoidal natural isomorphism of bimodule functors. -/
theorem exists_leftCentral_iso :
    ∃ e : Composite.leftCentral M ≅ leftFactor M ⋙ DrinfeldCenter.forget M.endCat,
      NatTrans.IsMonoidal e.hom ∧ ∀ (a : Center A.carrier) (m : M.carrier),
        ((endCat.toHom M).map (e.hom.app a)).1.app m =
          (ρᵣ (a.1 ⊙ₗ m : M.carrier) : (a.1 ⊙ₗ m : M.carrier) ⊙ᵣ 𝟙_ B.carrier ≅ _).hom := by
  refine ⟨NatIso.ofComponents (fun a => (leftUnitIso M a).mop) fun f =>
    MonoidalOpposite.hom_ext (leftUnitIso_natural M f), ⟨?_, fun a a' => ?_⟩, leftUnitIso_app M⟩
  · refine MonoidalOpposite.hom_ext (BimoduleFunctor.hom_ext ?_)
    ext m
    refine (congrArg₂ (· ≫ ·) (ε_leftCentral_app M m) (leftUnitIso_app M (𝟙_ _) m)).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (ε_leftFactor_app M m).symm)
    exact (congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)
  · refine MonoidalOpposite.hom_ext (BimoduleFunctor.hom_ext ?_)
    ext m
    refine (congrArg₂ (· ≫ ·) (μ_leftCentral_app M a a' m) (leftUnitIso_app M (a ⊗ a') m)).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (μ_leftFactor_app M a a' m)).symm
    refine (Category.assoc _ _ _).trans ((leftTensorator_comp_unitor M a.1 a'.1 m).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact congrArg₂ (fun p q => (a.1 ⊴ₗ p) ⊵ᵣ 𝟙_ B.carrier ≫ q) (leftUnitIso_app M a' m).symm
      (leftUnitIso_app M a (a'.1 ⊙ₗ m)).symm

end Left

section Right

/-- The functor `z ↦ - ⊙ᵣ z` from the centre of `B` to the centre of the bimodule endofunctors, for
the order of composition in which `F ⊗ G` is `F` after `G`. -/
def rightFactor : DrinfeldCenter B.carrier ⥤ DrinfeldCenter M.endCat :=
  𝟭 _ ⋙ M.rightCentreFunctor ⋙ DrinfeldCenter.toMonoidalOpposite M.oppositeEndCat

/-- The monoidal structure of `z ↦ - ⊙ᵣ z`, in which the inverse half-braidings exchange the
factors. -/
instance : (rightFactor M).Monoidal :=
  letI := inverseMonodromyMonoidal (DrinfeldCenter B.carrier)
  inferInstanceAs
    (𝟭 _ ⋙ M.rightCentreFunctor ⋙ DrinfeldCenter.toMonoidalOpposite M.oppositeEndCat).Monoidal

/-- The unit constraint of `z ↦ - ⊙ᵣ z` is that of the action. -/
theorem ε_rightFactor_app (m : M.carrier) :
    ((endCat.toHom M).map (ε (rightFactor M ⋙ DrinfeldCenter.forget M.endCat))).1.app m =
      (ρᵣ m : m ⊙ᵣ 𝟙_ B.carrier ≅ m).inv := by
  have h : m ⊴ᵣ (𝟙 (𝟙_ B.carrier) ≫ 𝟙 (𝟙_ B.carrier)) = 𝟙 _ := by simp
  change 𝟙 _ ≫ (𝟙 _ ≫ (ρᵣ m).inv) ≫ m ⊴ᵣ (𝟙 (𝟙_ B.carrier) ≫ 𝟙 (𝟙_ B.carrier)) = _
  exact (Category.id_comp _).trans ((congrArg₂ (· ≫ ·) (Category.id_comp _) h).trans
    (Category.comp_id _))

/-- The tensorator of `z ↦ - ⊙ᵣ z` is the associator of the action followed by the inverse
half-braiding. -/
theorem μ_rightFactor_app (z z' : Center B.carrier) (m : M.carrier) :
    ((endCat.toHom M).map (μ (rightFactor M ⋙ DrinfeldCenter.forget M.endCat) z z')).1.app m =
      (αᵣ m z'.1 z.1).inv ≫ m ⊴ᵣ (z.2.β z'.1).inv := by
  let Φ : DrinfeldCenter M.oppositeEndCat ⥤ M.carrier :=
    DrinfeldCenter.forget M.oppositeEndCat ⋙ oppositeEndCat.toHom M ⋙
      { obj := fun F => F.toFunctor.obj m, map := fun η => η.1.app m }
  have h₁ : Φ.map (β_ (M.rightCentreFunctor.obj z) (M.rightCentreFunctor.obj z')).inv ≫
      Φ.map (μ M.rightCentreFunctor z z') = (αᵣ m z'.1 z.1).inv ≫ m ⊴ᵣ (z'.2.β z.1).hom := by
    refine (Iso.inv_comp_eq (Φ.mapIso
      (β_ (M.rightCentreFunctor.obj z) (M.rightCentreFunctor.obj z')))).2 ?_
    change (αᵣ m z.1 z'.1).inv =
      ((αᵣ m z.1 z'.1).inv ≫ m ⊴ᵣ (z'.2.β z.1).inv ≫ (αᵣ m z'.1 z.1).hom) ≫
        (αᵣ m z'.1 z.1).inv ≫ m ⊴ᵣ (z'.2.β z.1).hom
    simp
  have h₂ : (z'.2.β z.1).hom ≫ (DrinfeldCenter.forget B.carrier).map
      ((β_ (z' : DrinfeldCenter B.carrier) z).inv ≫ (β_ (z : DrinfeldCenter B.carrier) z').inv) =
        (z.2.β z'.1).inv :=
    (congrArg (_ ≫ ·) ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
      (DrinfeldCenter.forget_map_braiding_inv (z' : DrinfeldCenter B.carrier) z)
      (DrinfeldCenter.forget_map_braiding_inv (z : DrinfeldCenter B.carrier) z')))).trans
        (Iso.hom_inv_id_assoc _ _)
  refine (Category.id_comp _).trans ((congrArg (· ≫ _)
    ((congrArg (· ≫ _) (Category.id_comp _)).trans h₁)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((MonoidalRightAction.actionHomRight_comp _ _ _).symm.trans (congrArg (m ⊴ᵣ ·) h₂)))

/-- The unit constraint of `TensorCat.FinBimodCat.Composite.rightCentral`, componentwise. -/
theorem ε_rightCentral_app (m : M.carrier) :
    ((endCat.toHom M).map (ε (Composite.rightCentral M))).1.app m =
      (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).inv ≫ (ρᵣ (𝟙_ A.carrier ⊙ₗ m : M.carrier)).inv := by
  have h (x : A.carrier) (m : M.carrier) (d : B.carrier) :
      (𝟙 x ⊵ₗ m) ⊵ᵣ d ≫ (x ⊙ₗ m : M.carrier) ⊴ᵣ 𝟙 d = 𝟙 _ := by simp
  change 𝟙 _ ≫ ((endCat.toHom M).map ((DrinfeldCenter.forget M.endCat).map
      (ε M.endCentreFunctor ≫ M.endCentreFunctor.map (X := 𝟙_ _) (Y := 𝟙_ _) (Prod.mkHom
        (𝟙 (𝟙_ (DrinfeldCenter A.carrier))) (𝟙 (𝟙_ (DrinfeldCenter B.carrier))))))).1.app m = _
  exact (Category.id_comp _).trans ((congrArg₂ (· ≫ ·) (ε_endCentreFunctor_app ..)
    ((endCentreFunctor_map_app ..).trans (h _ _ _))).trans (Category.comp_id _))

/-- The tensorator of `TensorCat.FinBimodCat.Composite.rightCentral`, componentwise. -/
theorem μ_rightCentral_app (z z' : DrinfeldCenter B.carrier) (m : M.carrier) :
    ((endCat.toHom M).map (μ (Composite.rightCentral M) z z')).1.app m =
      ((BimoduleCategory.middleAssocIso (𝟙_ A.carrier) (𝟙_ A.carrier ⊙ₗ m : M.carrier)
            z'.1).inv ⊵ᵣ z.1 ≫
        ((αₗ (𝟙_ A.carrier) (𝟙_ A.carrier) m).inv ⊵ᵣ z'.1) ⊵ᵣ z.1 ≫
          (αᵣ ((𝟙_ A.carrier ⊗ 𝟙_ A.carrier) ⊙ₗ m : M.carrier) z'.1 z.1).inv ≫
            ((𝟙_ A.carrier ⊗ 𝟙_ A.carrier) ⊙ₗ m : M.carrier) ⊴ᵣ (z.2.β z'.1).inv) ≫
        ((λ_ (𝟙_ A.carrier)).hom ⊵ₗ m) ⊵ᵣ (z.1 ⊗ z'.1) := by
  change 𝟙 _ ≫ ((endCat.toHom M).map ((DrinfeldCenter.forget M.endCat).map
      (μ M.endCentreFunctor (𝟙_ _, z) (𝟙_ _, z') ≫ M.endCentreFunctor.map
        (Prod.mkHom (λ_ (𝟙_ (DrinfeldCenter A.carrier))).hom (𝟙 (z ⊗ z')))))).1.app m = _
  exact (Category.id_comp _).trans (congrArg₂ (· ≫ ·) (μ_endCentreFunctor_app ..)
    ((endCentreFunctor_map_app ..).trans
      ((congrArg (_ ≫ ·) (MonoidalRightAction.actionHomRight_id _ _)).trans (Category.comp_id _))))

/-- The unit on the left can be removed before or after two right translations are composed. -/
theorem rightTensorator_comp_unitor {y y' w : B.carrier} (σ : y' ⊗ y ⟶ w) (m : M.carrier) :
    ((BimoduleCategory.middleAssocIso (𝟙_ A.carrier) (𝟙_ A.carrier ⊙ₗ m : M.carrier) y').inv ⊵ᵣ y ≫
        ((αₗ (𝟙_ A.carrier) (𝟙_ A.carrier) m).inv ⊵ᵣ y') ⊵ᵣ y ≫
          (αᵣ ((𝟙_ A.carrier ⊗ 𝟙_ A.carrier) ⊙ₗ m : M.carrier) y' y).inv ≫
            ((𝟙_ A.carrier ⊗ 𝟙_ A.carrier) ⊙ₗ m : M.carrier) ⊴ᵣ σ) ≫
        ((λ_ (𝟙_ A.carrier)).hom ⊵ₗ m) ⊵ᵣ w ≫ (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ w =
      (𝟙_ A.carrier ⊴ₗ ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ y')) ⊵ᵣ y ≫
        (λₗ (m ⊙ᵣ y') : 𝟙_ A.carrier ⊙ₗ (m ⊙ᵣ y') ≅ _).hom ⊵ᵣ y ≫ (αᵣ m y' y).inv ≫ m ⊴ᵣ σ := by
  have h := BimoduleCategory.triangle_left (C := A.carrier) (D := B.carrier)
    (M := (M.carrier : Type v)) (𝟙_ A.carrier ⊙ₗ m : M.carrier) y'
  have hl : (𝟙_ A.carrier ⊴ₗ ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ y')) ⊵ᵣ y ≫
      (λₗ (m ⊙ᵣ y') : 𝟙_ A.carrier ⊙ₗ (m ⊙ᵣ y') ≅ _).hom ⊵ᵣ y =
      ((BimoduleCategory.middleAssocIso (𝟙_ A.carrier) (𝟙_ A.carrier ⊙ₗ m : M.carrier) y').inv ≫
        ((αₗ (𝟙_ A.carrier) (𝟙_ A.carrier) m).inv ≫ (λ_ (𝟙_ A.carrier)).hom ⊵ₗ m) ⊵ᵣ y' ≫
          (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ y') ⊵ᵣ y := by
    rw [← MonoidalRightAction.comp_actionHomLeft, ← MonoidalLeftAction.actionUnitIso_hom_naturality,
      MonoidalLeftAction.leftUnitor_actionHom, Iso.inv_hom_id_assoc, ← h, Category.assoc,
      Iso.inv_hom_id_assoc]
  have hσ {p q : M.carrier} (f : p ⟶ q) : p ⊴ᵣ σ ≫ f ⊵ᵣ w = f ⊵ᵣ (y' ⊗ y) ≫ q ⊴ᵣ σ :=
    MonoidalRightAction.action_exchange _ _
  rw [reassoc_of% hl]
  simp only [← MonoidalRightAction.comp_actionHomLeft, Category.assoc, hσ]
  simp [-MonoidalLeftAction.leftUnitor_actionHom]

/-- Removing the unit on the left of a right translation. -/
def rightUnitIso (z : Center B.carrier) :
    M.actCenterObj (𝟙_ (Center A.carrier)) ≫ M.actCenterRightObj z ≅ M.actCenterRightObj z :=
  (Bicategory.whiskerRightIso M.actCenterUnitIso (M.actCenterRightObj z)).symm ≪≫
    Bicategory.leftUnitor (M.actCenterRightObj z)

/-- The unit on the left is removed by the unitor of the action. -/
theorem rightUnitIso_app (z : Center B.carrier) (m : M.carrier) :
    (rightUnitIso M z).hom.1.app m = (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ z.1 :=
  Category.comp_id ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ z.1)

/-- Removing the unit is natural. -/
theorem rightUnitIso_natural {z z' : Center B.carrier} (f : z ⟶ z') :
    (endCat.toHom M).map ((Composite.rightCentral M).map f) ≫ (rightUnitIso M z').hom =
      (rightUnitIso M z).hom ≫ M.actCenterRightMap f := BimoduleFunctor.hom_ext <| by
  have h (m : M.carrier) {y y' : B.carrier} (g : y ⟶ y') :
      ((𝟙 (𝟙_ A.carrier) ⊵ₗ m) ⊵ᵣ y ≫ (𝟙_ A.carrier ⊙ₗ m : M.carrier) ⊴ᵣ g) ≫
        (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ y' =
      (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ y ≫ m ⊴ᵣ g := by
    simp [MonoidalRightAction.action_exchange]
  ext m
  exact (congrArg₂ (· ≫ ·) (endCentreFunctor_map_app ..) (rightUnitIso_app M z' m)).trans
    ((h m f.f).trans (congrArg (· ≫ _) (rightUnitIso_app M z m)).symm)

/-- The functor `TensorCat.FinBimodCat.Composite.rightCentral`, which sends a central object `z` to
`m ↦ (𝟙 ⊙ₗ m) ⊙ᵣ z`, is isomorphic to the functor `TensorCat.FinBimodCat.rightCentreFunctor`, which
sends `z` to `m ↦ m ⊙ᵣ z`, followed by the functor that forgets the half-braidings: the unitors of
the left action are a monoidal natural isomorphism of bimodule functors. -/
theorem exists_rightCentral_iso :
    ∃ e : Composite.rightCentral M ≅ rightFactor M ⋙ DrinfeldCenter.forget M.endCat,
      NatTrans.IsMonoidal e.hom ∧ ∀ (z : Center B.carrier) (m : M.carrier),
        ((endCat.toHom M).map (e.hom.app z)).1.app m =
          (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ z.1 := by
  refine ⟨NatIso.ofComponents (fun z => (rightUnitIso M z).mop) fun f =>
    MonoidalOpposite.hom_ext (rightUnitIso_natural M f), ⟨?_, fun z z' => ?_⟩, rightUnitIso_app M⟩
  · refine MonoidalOpposite.hom_ext (BimoduleFunctor.hom_ext ?_)
    ext m
    refine (congrArg₂ (· ≫ ·) (ε_rightCentral_app M m) (rightUnitIso_app M (𝟙_ _) m)).trans ?_
    refine Eq.trans ?_ (ε_rightFactor_app M m).symm
    have h (m : M.carrier) : ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).inv ≫
        (ρᵣ (𝟙_ A.carrier ⊙ₗ m : M.carrier) : _ ⊙ᵣ 𝟙_ B.carrier ≅ _).inv) ≫
          (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ 𝟙_ B.carrier = (ρᵣ m).inv := by simp
    exact h m
  · refine MonoidalOpposite.hom_ext (BimoduleFunctor.hom_ext ?_)
    ext m
    refine (congrArg₂ (· ≫ ·) (μ_rightCentral_app M z z' m)
      (rightUnitIso_app M (z ⊗ z') m)).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (μ_rightFactor_app M z z' m)).symm
    refine (Category.assoc _ _ _).trans
      ((rightTensorator_comp_unitor M (z.2.β z'.1).inv m).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact congrArg₂ (fun p q => (𝟙_ A.carrier ⊴ₗ p) ⊵ᵣ z.1 ≫ q) (rightUnitIso_app M z' m).symm
      (rightUnitIso_app M z (m ⊙ᵣ z'.1)).symm

end Right

end Published.Links.CentralFactors
