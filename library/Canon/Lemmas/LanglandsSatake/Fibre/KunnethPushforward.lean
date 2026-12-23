/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.PushforwardModule
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalFamily
import Canon.Lemmas.LanglandsSatake.Fibre.PairClassesKunneth

/-!
# The classes of the direct image of an external product

Along a map `σ` out of a product of two varieties with exact direct image, as a closed immersion
has, a fundamental family carries the classes of a module to those of its direct image. With the
Künneth formula classes bijective onto those of `A` and `B` give an equivalence of their tensor
product with the classes of `σ_* (A ⊠ B)`, which then have finite dimension when the two factors
have.

## Main results

* `LanglandsSatake.exists_kunneth_pushforward`
* `LanglandsSatake.finiteDimensional_classes_pushforward`
* `LanglandsSatake.exists_kunneth_closedImmersion`
-/

universe w t v v' u u'

open CategoryTheory Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison
open scoped TensorProduct

noncomputable section

namespace LanglandsSatake

/-- A family which composes bijectively with the classes of a functor carries an equivalence of a
tensor product with the classes of a module to one with those of its image. -/
theorem exists_linearEquiv_gradedComp {k : Type t} [Field k] {C : Type u'} [Category.{v'} C]
    [Abelian C] [Linear k C] [HasExt.{w} C] {D : Type u} [Category.{v} D] [Abelian D] [Linear k D]
    [HasExt.{w} D] (F : C ⥤ D) [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {H H' : Type*} [AddCommGroup H] [Module k H] [AddCommGroup H']
    [Module k H'] {A M : C} {B : D} {f : H → H' → ∀ l, Ext.{w} A M l}
    (h : ∃ e : H ⊗[k] H' ≃ₗ[k] ∀ l, Ext.{w} A M l, ∀ x y, e (x ⊗ₜ y) = f x y)
    (γ : ∀ c, Ext.{w} B (F.obj A) c)
    (hγ : Function.Bijective fun x : ∀ l, Ext.{w} A M l => gradedComp γ (gradedMap F x)) :
    ∃ g : H ⊗[k] H' ≃ₗ[k] ∀ l, Ext.{w} B (F.obj M) l,
      ∀ x y, g (x ⊗ₜ y) = gradedComp γ (gradedMap F (f x y)) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.trans (LinearEquiv.ofBijective
    { toFun := fun x => gradedComp γ (gradedMap F x)
      map_add' := fun x y => by rw [gradedMap_add, gradedComp_add]
      map_smul' := fun r x => by rw [gradedMap_smul, gradedComp_smul]; rfl } hγ), fun x y => ?_⟩
  exact congrArg (fun z => gradedComp γ (gradedMap F z)) (he x y)

section Family

variable {k : Type u} [Field k] [CharZero k] {X Y : SmoothVariety k}
  {W : Over (Spec (CommRingCat.of k))}
  [Smooth X.obj.hom] [Smooth Y.obj.hom] [Smooth (X.obj ⨯ Y.obj).hom] [Smooth W.hom]
  (σ : X.obj ⨯ Y.obj ⟶ W)
  [PreservesFiniteLimits (pushforwardDModule σ)]
  [PreservesFiniteColimits (pushforwardDModule σ)]
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X.obj))]
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y.obj))]
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf (X.obj ⨯ Y.obj)))]
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf W))]
  {A : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
  {B : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
  (hA : isQuasicoherentDModule X.obj A) (hB : isQuasicoherentDModule Y.obj B)
  {HA HB : Type*} [AddCommGroup HA] [Module k HA] [AddCommGroup HB] [Module k HB]
  (fA : HA →ₗ[k] ∀ n, Ext.{w} (structureModule X.obj) A n) (hfA : Function.Bijective fA)
  (fB : HB →ₗ[k] ∀ n, Ext.{w} (structureModule Y.obj) B n) (hfB : Function.Bijective fB)
  {O : SheafOfModules.{u} (differentialOperatorSheaf (X.obj ⨯ Y.obj))}
  (v : O ≅ ((externalProduct X.obj Y.obj).obj (structureModule X.obj)).obj (structureModule Y.obj))
  {OW : SheafOfModules.{u} (differentialOperatorSheaf W)}
  (γ : ∀ c, Ext.{w} OW ((pushforwardDModule σ).obj O) c)
  (hγ : Function.Bijective fun x : ∀ l, Ext.{w} O (((externalProduct X.obj Y.obj).obj A).obj B) l =>
    gradedComp γ (gradedMap (pushforwardDModule σ) x))

include hA hB hfA hfB hγ in
/-- **The Künneth equivalence of a direct image.** -/
theorem exists_kunneth_pushforward :
    ∃ e : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext.{w} OW
        ((pushforwardDModule σ).obj (((externalProduct X.obj Y.obj).obj A).obj B)) n,
      ∀ x y, e (x ⊗ₜ y) = gradedComp γ (gradedMap (pushforwardDModule σ) (gradedPre v.hom
        (productClasses.{u, w} k (externalProduct X.obj Y.obj) (structureModule X.obj) A
          (structureModule Y.obj) B (fA x) (fB y)))) := by
  exact exists_linearEquiv_gradedComp (pushforwardDModule σ)
    (exists_classes_kunneth hA hB fA hfA fB hfB v) γ hγ

include hA hB hfA hfB v hγ in
/-- The classes of the direct image have finite dimension. -/
theorem finiteDimensional_classes_pushforward [FiniteDimensional k HA] [FiniteDimensional k HB] :
    FiniteDimensional k (∀ n, Ext.{w} OW
      ((pushforwardDModule σ).obj (((externalProduct X.obj Y.obj).obj A).obj B)) n) := by
  obtain ⟨e, -⟩ := exists_kunneth_pushforward σ hA hB fA hfA fB hfB v γ hγ
  exact Module.Finite.equiv e

end Family

section ClosedImmersion

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X Y : SmoothVariety k}
  {W : Over (Spec (CommRingCat.of k))}
  [Smooth X.obj.hom] [Smooth Y.obj.hom] [Smooth (X.obj ⨯ Y.obj).hom]
  [QuasiCompact (X.obj ⨯ Y.obj).hom] [Smooth W.hom] [QuasiCompact W.hom]
  (σ : X.obj ⨯ Y.obj ⟶ W) [IsClosedImmersion σ.left]
  [PreservesFiniteLimits (pushforwardDModule σ)]
  [PreservesFiniteColimits (pushforwardDModule σ)]
  {A : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
  {B : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
  (hA : isQuasicoherentDModule X.obj A) (hB : isQuasicoherentDModule Y.obj B)
  {HA HB : Type*} [AddCommGroup HA] [Module k HA] [AddCommGroup HB] [Module k HB]
  (fA : HA →ₗ[k] ∀ n, Ext.{u} (structureModule X.obj) A n) (hfA : Function.Bijective fA)
  (fB : HB →ₗ[k] ∀ n, Ext.{u} (structureModule Y.obj) B n) (hfB : Function.Bijective fB)
  (v : structureModule (X.obj ⨯ Y.obj) ≅
    ((externalProduct X.obj Y.obj).obj (structureModule X.obj)).obj (structureModule Y.obj))

include hA hB hfA hfB in
/-- **The Künneth equivalence at a closed immersion**, of any codimensions. -/
theorem exists_kunneth_closedImmersion :
    ∃ γ : ∀ c, Ext.{u} (structureModule W)
        ((pushforwardDModule σ).obj (structureModule (X.obj ⨯ Y.obj))) c,
      (∀ M, Function.Bijective fun x : ∀ l, Ext.{u} (structureModule (X.obj ⨯ Y.obj)) M l =>
        gradedComp γ (gradedMap (pushforwardDModule σ) x)) ∧
      (∀ m : ℕ, gradedPost γ ((pushforwardDModule σ).map (dimensionProjection (X.obj ⨯ Y.obj) m)) ∈
        degreeClasses (-(m : ℤ)) (structureModule W)
          ((pushforwardDModule σ).obj (structureModule (X.obj ⨯ Y.obj)))) ∧
      ∃ e : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext.{u} (structureModule W)
          ((pushforwardDModule σ).obj (((externalProduct X.obj Y.obj).obj A).obj B)) n,
        ∀ x y, e (x ⊗ₜ y) = gradedComp γ (gradedMap (pushforwardDModule σ) (gradedPre v.hom
          (productClasses.{u, u} k (externalProduct X.obj Y.obj) (structureModule X.obj) A
            (structureModule Y.obj) B (fA x) (fB y)))) := by
  exact (exists_fundamentalFamily σ).imp fun γ hγ =>
    ⟨hγ.1, hγ.2, exists_kunneth_pushforward σ hA hB fA hfA fB hfB v γ (hγ.1 _)⟩

end ClosedImmersion

end LanglandsSatake

end
