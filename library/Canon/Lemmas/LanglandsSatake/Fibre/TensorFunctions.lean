/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.ExternalProduct.TensorModules
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TensorSection
import Canon.Lemmas.LanglandsSatake.Pinning.TransferPullbackStalk

/-!
# The tensor product over the functions as a functor of two modules

On a smooth scheme over a field of characteristic zero the tensor product over the functions of
two D-modules is, on stalks, their tensor product over the local rings. So it is additive in each
factor, takes short exact sequences that split on stalks to short exact sequences, and is exact
in one factor when the other has flat stalks.

## Main definitions

* `LanglandsSatake.tensorFunctor`: `(M, N) ↦ M ⊗_O N`, the curried `tensorModules`.
* `LanglandsSatake.tensorStalkEquiv`: its stalks.

## Main results

* `LanglandsSatake.tensorStalkEquiv_map`: naturality.
* `LanglandsSatake.shortExact_map_tensorFunctor`: sequences split on stalks.
* `LanglandsSatake.exact_tensorFunctor_flip`: exactness.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex ClassicalLanglands LanglandsStatement SheafOfModules
open scoped TensorProduct

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The tensor product over the functions as a functor of two modules. -/
abbrev tensorFunctor : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf X) :=
  Functor.curry.obj (tensorModules X)

variable {X} [CharZero k] [Smooth X.hom]

/-- The stalks of the tensor product are the tensor products of the stalks. -/
def tensorStalkEquiv (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) (x : X.left) :
    StalkModule X M x ⊗[X.left.presheaf.stalk x] StalkModule X N x ≃+
      ↑((stalkAb (differentialOperatorSheaf X) x).obj (((tensorFunctor X).obj M).obj N)) :=
  AddEquiv.ofBijective (tensorStalkMap M N x) (bijective_tensorStalkMap M N x)

/-- A functor of two variables at a pair of maps, factor by factor. -/
theorem curry_map_app_comp_obj_map {A B D : Type*} [Category* A] [Category* B] [Category* D]
    (T : A × B ⥤ D) {a a' : A} {b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    ((Functor.curry.obj T).map f).app b ≫ ((Functor.curry.obj T).obj a').map g =
      T.map ((f, g) : (a, b) ⟶ (a', b')) :=
  (T.map_comp _ _).symm.trans
    (congrArg T.map (Prod.ext (Category.comp_id f) (Category.id_comp g)))

/-- A functor that applies three functors in turn to a pair, on maps. -/
theorem heq_map_of_eq_prod_comp {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [HasZeroMorphisms B] {ι : Type*} {c : ComplexShape ι} {i : ι} {A' : Type*} [Category* A']
    (F : A ⥤ A') (E : A' × A' ⥤ HomologicalComplex B c) (S : B ⥤ D) {T : A × A ⥤ D}
    (h : T = F.prod F ⋙ E ⋙ HomologicalComplex.eval _ c i ⋙ S) {M M' N N' : A} (φ : M ⟶ M')
    (ψ : N ⟶ N') :
    HEq (T.map ((φ, ψ) : (M, N) ⟶ (M', N')))
      (S.map ((E.map ((F.map φ, F.map ψ) : (F.obj M, F.obj N) ⟶ (F.obj M', F.obj N'))).f i)) := by
  subst h
  rfl

omit [CharZero k] [Smooth X.hom] in
/-- The tensor product of two maps of modules is that of the two maps of complexes. -/
theorem tensorModules_map {M M' N N' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (φ : M ⟶ M') (ψ : N ⟶ N') :
    (tensorModules X).map ((φ, ψ) : (M, N) ⟶ (M', N')) =
      (bidifferentialBimodule X).sheafTensorOnSheaves.map (((externalTensor X).map
        (((single _ (ComplexShape.up ℤ) 0).map φ, (single _ (ComplexShape.up ℤ) 0).map ψ) :
          ((single _ (ComplexShape.up ℤ) 0).obj M, (single _ (ComplexShape.up ℤ) 0).obj N) ⟶
            ((single _ (ComplexShape.up ℤ) 0).obj M', (single _ (ComplexShape.up ℤ) 0).obj N'))).f
              0) :=
  eq_of_heq (heq_map_of_eq_prod_comp
    (single (SheafOfModules.{u} (differentialOperatorSheaf X)) (ComplexShape.up ℤ) 0)
    (externalTensor X) (bidifferentialBimodule X).sheafTensorOnSheaves
    (show tensorModules X = (single _ (ComplexShape.up ℤ) 0).prod (single _ (ComplexShape.up ℤ) 0) ⋙
      externalTensor X ⋙ HomologicalComplex.eval _ (ComplexShape.up ℤ) 0 ⋙
        (bidifferentialBimodule X).sheafTensorOnSheaves from rfl) φ ψ)

omit [CharZero k] [Smooth X.hom] in
/-- A map of sheaves of modules on stalks is that of the underlying presheaves. -/
theorem stalkAb_map_apply {A B : SheafOfModules.{u} (differentialOperatorSheaf X)} (g : A ⟶ B)
    (x : X.left) (a : (stalkAb (differentialOperatorSheaf X) x).obj A) :
    (stalkAb (differentialOperatorSheaf X) x).map g a =
      (DerivedTensor.moduleStalk (differentialOperatorSheaf X).obj x).map g.val a :=
  rfl

/-- The stalks of the tensor product are natural. -/
theorem tensorStalkEquiv_map {M M' N N' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (φ : M ⟶ M') (ψ : N ⟶ N') (x : X.left)
    (t : StalkModule X M x ⊗[X.left.presheaf.stalk x] StalkModule X N x) :
    (stalkAb (differentialOperatorSheaf X) x).map
        (((tensorFunctor X).map φ).app N ≫ ((tensorFunctor X).obj M').map ψ)
        (tensorStalkEquiv M N x t) =
      tensorStalkEquiv M' N' x
        (TensorProduct.map (stalkLinearMap φ x) (stalkLinearMap ψ x) t) := by
  let S := single (SheafOfModules.{u} (differentialOperatorSheaf X)) (ComplexShape.up ℤ) 0
  rw [curry_map_app_comp_obj_map, tensorModules_map]
  refine ((stalkAb_map_apply _ _ _).trans
    (stalkTensorMap_naturality (S.map φ) (S.map ψ) x _)).trans
      (congrArg (stalkTensorMap (S.obj M') (S.obj N') x) ?_)
  have h : ∀ {A B : SheafOfModules.{u} (differentialOperatorSheaf X)} (g : A ⟶ B),
      (stalkLinearMap ((S.map g).f 0) x) ∘ₗ
          stalkLinearMap (singleObjXSelf (ComplexShape.up ℤ) 0 A).inv x =
        stalkLinearMap (singleObjXSelf (ComplexShape.up ℤ) 0 B).inv x ∘ₗ stalkLinearMap g x :=
    fun {A B} g => LinearMap.ext fun a => ConcreteCategory.congr_hom
      (((stalkAb (differentialOperatorSheaf X) x).map_comp _ _).symm.trans
        ((congrArg _ (show (singleObjXSelf (ComplexShape.up ℤ) 0 A).inv ≫ (S.map g).f 0 =
            g ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 B).inv by
          rw [single_map_f_self]; simp)).trans
          ((stalkAb (differentialOperatorSheaf X) x).map_comp _ _))) a
  change TensorProduct.map _ _ (TensorProduct.map _ _ t) =
    TensorProduct.map _ _ (TensorProduct.map _ _ t)
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, h, h, TensorProduct.map_comp,
    LinearMap.comp_apply]

/-- The tensor product with a fixed first factor on stalks. -/
theorem tensorStalkEquiv_map_right (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf X)} (ψ : N ⟶ N') (x : X.left)
    (t : StalkModule X M x ⊗[X.left.presheaf.stalk x] StalkModule X N x) :
    (stalkAb (differentialOperatorSheaf X) x).map (((tensorFunctor X).obj M).map ψ)
        (tensorStalkEquiv M N x t) =
      tensorStalkEquiv M N' x ((stalkLinearMap ψ x).lTensor _ t) := by
  have h := tensorStalkEquiv_map (𝟙 M) ψ x t
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  refine h.trans (congrArg _ (congrArg (fun f => TensorProduct.map f (stalkLinearMap ψ x) t) ?_))
  exact LinearMap.ext fun a => ConcreteCategory.congr_hom
    ((stalkAb (differentialOperatorSheaf X) x).map_id M) a

/-- The tensor product with a fixed second factor on stalks. -/
theorem tensorStalkEquiv_map_left {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (φ : M ⟶ M') (N : SheafOfModules.{u} (differentialOperatorSheaf X)) (x : X.left)
    (t : StalkModule X M x ⊗[X.left.presheaf.stalk x] StalkModule X N x) :
    (stalkAb (differentialOperatorSheaf X) x).map (((tensorFunctor X).map φ).app N)
        (tensorStalkEquiv M N x t) =
      tensorStalkEquiv M' N x ((stalkLinearMap φ x).rTensor _ t) := by
  have h := tensorStalkEquiv_map φ (𝟙 N) x t
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  refine h.trans (congrArg _ (congrArg (fun f => TensorProduct.map (stalkLinearMap φ x) f t) ?_))
  exact LinearMap.ext fun a => ConcreteCategory.congr_hom
    ((stalkAb (differentialOperatorSheaf X) x).map_id N) a

instance (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((tensorFunctor X).obj M).Additive where
  map_add {N N' φ ψ} := hom_ext_stalkAb fun x => ConcreteCategory.hom_ext _ _ fun t => by
    obtain ⟨t, rfl⟩ := (tensorStalkEquiv M N x).surjective t
    rw [(stalkAb (differentialOperatorSheaf X) x).map_add, AddCommGrpCat.hom_add_apply,
      tensorStalkEquiv_map_right,
      tensorStalkEquiv_map_right, tensorStalkEquiv_map_right, ← map_add, ← LinearMap.add_apply,
      ← LinearMap.lTensor_add]
    refine congrArg _ (congrArg (fun f => LinearMap.lTensor _ f t) ?_)
    exact LinearMap.ext fun a => ConcreteCategory.congr_hom
      ((stalkAb (differentialOperatorSheaf X) x).map_add (f := φ) (g := ψ)) a

instance (N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((tensorFunctor X).flip.obj N).Additive where
  map_add {M M' φ ψ} := hom_ext_stalkAb fun x => ConcreteCategory.hom_ext _ _ fun t => by
    obtain ⟨t, rfl⟩ := (tensorStalkEquiv M N x).surjective t
    rw [(stalkAb (differentialOperatorSheaf X) x).map_add, AddCommGrpCat.hom_add_apply]
    refine (tensorStalkEquiv_map_left (φ + ψ) N x t).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· + ·) (tensorStalkEquiv_map_left φ N x t)
      (tensorStalkEquiv_map_left ψ N x t)).symm
    rw [← map_add, ← LinearMap.add_apply, ← LinearMap.rTensor_add]
    refine congrArg _ (congrArg (fun f => LinearMap.rTensor _ f t) ?_)
    exact LinearMap.ext fun a => ConcreteCategory.congr_hom
      ((stalkAb (differentialOperatorSheaf X) x).map_add (f := φ) (g := ψ)) a

/-- A sequence of additive maps conjugate to a short exact one is short exact. -/
theorem shortExact_of_addEquiv {S : ShortComplex AddCommGrpCat.{u}} {A B C : Type u}
    [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C] (eA : A ≃+ S.X₁) (eB : B ≃+ S.X₂)
    (eC : C ≃+ S.X₃) {f : A →+ B} {g : B →+ C} (hf : ∀ a, S.f (eA a) = eB (f a))
    (hg : ∀ b, S.g (eB b) = eC (g b)) (hi : Function.Injective f) (hex : Function.Exact f g)
    (hs : Function.Surjective g) : S.ShortExact := by
  refine ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff_function_exact _).2 fun b => ?_)
    ((AddCommGrpCat.mono_iff_injective _).2 fun a a' h => ?_)
    ((AddCommGrpCat.epi_iff_surjective _).2 fun c => ?_)
  · obtain ⟨b, rfl⟩ := eB.surjective b
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := (hex b).1 (eC.injective ((hg b).symm.trans (h.trans (map_zero eC).symm)))
      exact ⟨eA a, hf a⟩
    · rintro ⟨a, ha⟩
      obtain ⟨a, rfl⟩ := eA.surjective a
      rw [← eB.injective ((hf a).symm.trans ha)]
      exact (hg (f a)).trans ((congrArg eC ((hex _).2 ⟨a, rfl⟩)).trans (map_zero eC))
  · obtain ⟨a, rfl⟩ := eA.surjective a
    obtain ⟨a', rfl⟩ := eA.surjective a'
    exact congrArg eA (hi (eB.injective ((hf a).symm.trans (h.trans (hf a')))))
  · obtain ⟨c, rfl⟩ := eC.surjective c
    obtain ⟨b, rfl⟩ := hs c
    exact ⟨eB b, hg b⟩

/-- **Tensoring keeps a sequence short exact if it splits on stalks.** -/
theorem shortExact_map_tensorFunctor (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))} (hS : S.ShortExact)
    (hs : ∀ x, ∃ s : StalkModule X S.X₃ x →ₗ[X.left.presheaf.stalk x] StalkModule X S.X₂ x,
      stalkLinearMap S.g x ∘ₗ s = LinearMap.id) :
    (S.map ((tensorFunctor X).obj M)).ShortExact := by
  refine (shortExact_iff_stalkAb _).2 fun x => ?_
  obtain ⟨s, hs⟩ := hs x
  have hx := hS.map_of_exact (stalkAb (differentialOperatorSheaf X) x)
  have hsurj : Function.Surjective (stalkLinearMap S.g x) :=
    (AddCommGrpCat.epi_iff_surjective _).1 hx.epi_g
  have hinj : Function.Injective (stalkLinearMap S.f x) :=
    (AddCommGrpCat.mono_iff_injective _).1 hx.mono_f
  have hex : Function.Exact (stalkLinearMap S.f x) (stalkLinearMap S.g x) :=
    (ShortComplex.ab_exact_iff_function_exact _).1 hx.exact
  obtain ⟨l, hl⟩ := ((hex.split_tfae hinj hsurj).out 0 1).1
    (show ∃ l, stalkLinearMap S.g x ∘ₗ l = LinearMap.id from ⟨s, hs⟩)
  refine shortExact_of_addEquiv (tensorStalkEquiv M S.X₁ x) (tensorStalkEquiv M S.X₂ x)
    (tensorStalkEquiv M S.X₃ x) (f := ((stalkLinearMap S.f x).lTensor _).toAddMonoidHom)
    (g := ((stalkLinearMap S.g x).lTensor _).toAddMonoidHom)
    (tensorStalkEquiv_map_right M S.f x) (tensorStalkEquiv_map_right M S.g x) ?_
    (lTensor_exact _ hex hsurj) (LinearMap.lTensor_surjective _ hsurj)
  refine Function.LeftInverse.injective (g := l.lTensor _) fun t => ?_
  rw [LinearMap.toAddMonoidHom_coe, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hl,
    LinearMap.lTensor_id, LinearMap.id_apply]

/-- **Tensoring with a module with flat stalks is exact.** -/
theorem exact_tensorFunctor_flip (N : SheafOfModules.{u} (differentialOperatorSheaf X))
    (hN : ∀ x, Module.Flat (X.left.presheaf.stalk x) (StalkModule X N x)) :
    PreservesFiniteLimits ((tensorFunctor X).flip.obj N) ∧
      PreservesFiniteColimits ((tensorFunctor X).flip.obj N) := by
  refine (((tensorFunctor X).flip.obj N).exact_tfae.out 0 3).1 fun S hS => ?_
  refine (shortExact_iff_stalkAb _).2 fun x => ?_
  have := hN x
  have hx := hS.map_of_exact (stalkAb (differentialOperatorSheaf X) x)
  have hsurj : Function.Surjective (stalkLinearMap S.g x) :=
    (AddCommGrpCat.epi_iff_surjective _).1 hx.epi_g
  exact shortExact_of_addEquiv (tensorStalkEquiv S.X₁ N x) (tensorStalkEquiv S.X₂ N x)
    (tensorStalkEquiv S.X₃ N x) (f := ((stalkLinearMap S.f x).rTensor _).toAddMonoidHom)
    (g := ((stalkLinearMap S.g x).rTensor _).toAddMonoidHom)
    (tensorStalkEquiv_map_left S.f N x) (tensorStalkEquiv_map_left S.g N x)
    (Module.Flat.rTensor_preserves_injective_linearMap _
      ((AddCommGrpCat.mono_iff_injective _).1 hx.mono_f))
    (rTensor_exact _ ((ShortComplex.ab_exact_iff_function_exact _).1 hx.exact) hsurj)
    (LinearMap.rTensor_surjective _ hsurj)

end LanglandsSatake

end
