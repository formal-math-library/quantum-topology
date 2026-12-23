/-
Restriction of topologically free modules along a map of `h`-adic algebras.
-/
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Canon.Hadic.ModuleCategory
import Canon.Lemmas.Hadic.Linear

/-!
# Restriction of topologically free modules along an algebra map

Let `ψ : A' → A` be a map of algebras over the power series ring `k⟦X⟧`.  Restriction of scalars
along `ψ` is a functor from the topologically free `A`-modules to the topologically free
`A'`-modules: a module keeps its constant terms and `a` acts as `ψ a`.  When `ψ` is an
isomorphism this functor is an equivalence of categories.  When moreover `ψ` carries a coproduct,
a counit and an element `R'` of `A' ⊗̂ A'` to a coproduct, a counit and an element `R` of
`A ⊗̂ A`, the tensor products, the units and the braidings of the two categories of modules
correspond, with the identity as the comparison isomorphisms, and the equivalence is braided
monoidal.

* `Hadic.TopologicallyFreeModule.restrict ψ`: the restriction functor.
* `Hadic.TopologicallyFreeModule.isEquivalence_restrict`: restriction along an isomorphism of
  algebras is an equivalence of categories.
* `Hadic.TopologicallyFreeModule.restrictTensorIso`, `restrictUnitIso`: the comparison
  isomorphisms of the restriction functor.
* `Hadic.TopologicallyFreeModule.exists_equivalence_braided_restrict`: restriction along an
  isomorphism of quasitriangular algebras is a braided monoidal equivalence.

## Implementation notes

The tensor product of two restrictions and the restriction of a tensor product are two modules
with the same constant terms `V ⊗ W` and two actions that are equal but not definitionally
equal.  Identities between series of linear maps on them are therefore stated over `V ⊗ W`
itself (the `change` steps below), never over the constant terms of the two modules: asking
Lean to identify the latter directly makes it compare the two actions by unfolding the
completed tensor product.
-/

universe u v v'

open CategoryTheory PowerSeries
open scoped TensorProduct

namespace Hadic.TopologicallyFreeModule

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
  {A' : Type v'} [Ring A'] [Algebra k⟦X⟧ A']

/-- Restriction of scalars along an algebra map `ψ : A' → A`: a topologically free `A`-module
`V[[h]]` becomes the `A'`-module `V[[h]]` on which `a` acts as `ψ a`; morphisms keep their
series of linear maps. -/
noncomputable def restrict (ψ : A' →ₐ[k⟦X⟧] A) :
    TopologicallyFreeModule k A ⥤ TopologicallyFreeModule k A' where
  obj X := { V := X.V, ρ := X.ρ.comp ψ }
  map f := ⟨f.1, fun a => f.2 (ψ a)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### Restriction along an isomorphism is an equivalence -/

/-- Restriction along an isomorphism of algebras is fully faithful: a series of linear maps that
intertwines the actions of `A'` intertwines the actions of `A`. -/
noncomputable def fullyFaithfulRestrict (ψ : A' ≃ₐ[k⟦X⟧] A) :
    (restrict ψ.toAlgHom).FullyFaithful where
  preimage {X Y} f := ⟨f.1, fun a => by
    have h : Intertwines f.1 (X.ρ (ψ (ψ.symm a))) (Y.ρ (ψ (ψ.symm a))) := f.2 (ψ.symm a)
    rwa [AlgEquiv.apply_symm_apply] at h⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The topologically free `A`-module with the constant terms of a topologically free
`A'`-module, on which `a` acts as its preimage under an isomorphism `ψ : A' ≃ A`. -/
noncomputable def ofRestrict (ψ : A' ≃ₐ[k⟦X⟧] A) (Y : TopologicallyFreeModule k A') :
    TopologicallyFreeModule k A where
  V := Y.V
  ρ := Y.ρ.comp ψ.symm.toAlgHom

/-- Every topologically free `A'`-module is the restriction along an isomorphism `ψ : A' ≃ A`
of a topologically free `A`-module with the same constant terms. -/
theorem restrict_obj_ofRestrict (ψ : A' ≃ₐ[k⟦X⟧] A) (Y : TopologicallyFreeModule k A') :
    (restrict ψ.toAlgHom).obj (ofRestrict ψ Y) = Y := by
  obtain @⟨V, _, _, _, ρ⟩ := Y
  change TopologicallyFreeModule.mk V _ = TopologicallyFreeModule.mk V ρ
  congr 1
  apply AlgHom.ext
  intro a
  change ρ (ψ.symm (ψ a)) = ρ a
  rw [AlgEquiv.symm_apply_apply]

/-- Restriction along an isomorphism of algebras is an equivalence of categories. -/
theorem isEquivalence_restrict (ψ : A' ≃ₐ[k⟦X⟧] A) : (restrict ψ.toAlgHom).IsEquivalence where
  faithful := (fullyFaithfulRestrict ψ).faithful
  full := (fullyFaithfulRestrict ψ).full
  essSurj := ⟨fun Y => ⟨ofRestrict ψ Y, ⟨eqToIso (restrict_obj_ofRestrict ψ Y)⟩⟩⟩

/-! ### Restriction and the tensor product -/

/-- The action of `A' ⊗̂ A'` on `(V ⊗ W)[[h]]` through two actions of `A` composed with a map
`ψ : A' → A` is the action of `A ⊗̂ A` composed with `ψ ⊗̂ ψ`. -/
theorem tensorAction_mk_comp (ψ : A' →ₐ[k⟦X⟧] A) {V W : Type u} [AddCommGroup V] [Module k V]
    [Module.Free k V] [AddCommGroup W] [Module k W] [Module.Free k W]
    (ρV : A →ₐ[k⟦X⟧] FormalSeries (Module.End k V))
    (ρW : A →ₐ[k⟦X⟧] FormalSeries (Module.End k W)) :
    tensorAction (⟨V, ρV.comp ψ⟩ : TopologicallyFreeModule k A') ⟨W, ρW.comp ψ⟩ =
      (tensorAction (⟨V, ρV⟩ : TopologicallyFreeModule k A) ⟨W, ρW⟩).comp
        (completedTensorMap k ψ ψ) :=
  (congrArg (AlgHom.comp (FormalSeries.tensorLift (Module.End.rTensorAlgHom k V W)
    (Module.End.lTensorAlgHom k W V) commute_rTensor_lTensor))
      (completedTensorMap_comp k ρV ψ ρW ψ)).trans (AlgHom.comp_assoc _ _ _).symm

/-- On restricted modules the action of `A' ⊗̂ A'` on `(V ⊗ W)[[h]]` is the action of `A ⊗̂ A`
composed with `ψ ⊗̂ ψ`. -/
theorem tensorAction_restrict_eq (ψ : A' →ₐ[k⟦X⟧] A) (X Y : TopologicallyFreeModule k A) :
    tensorAction ((restrict ψ).obj X) ((restrict ψ).obj Y) =
      (tensorAction X Y).comp (completedTensorMap k ψ ψ) :=
  tensorAction_mk_comp ψ X.ρ Y.ρ

/-- On restricted modules an element of `A' ⊗̂ A'` acts on `(V ⊗ W)[[h]]` as its image in
`A ⊗̂ A`. -/
theorem tensorAction_restrict (ψ : A' →ₐ[k⟦X⟧] A) (X Y : TopologicallyFreeModule k A)
    (z : completedTensor k A' A') :
    tensorAction ((restrict ψ).obj X) ((restrict ψ).obj Y) z =
      tensorAction X Y (completedTensorMap k ψ ψ z) :=
  (DFunLike.congr_fun (tensorAction_restrict_eq ψ X Y) z).trans
    (AlgHom.comp_apply (tensorAction X Y) (completedTensorMap k ψ ψ) z)

/-- An element of `A` acts on a tensor product through its coproduct. -/
theorem tensorObj_ρ_apply (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)
    (X Y : TopologicallyFreeModule k A) (a : A) :
    (tensorObj Δ X Y).ρ a = tensorAction X Y (Δ a) :=
  rfl

/-- An element of `A'` acts on a restricted module as its image in `A`. -/
theorem restrict_obj_ρ_apply (ψ : A' →ₐ[k⟦X⟧] A) (X : TopologicallyFreeModule k A) (a : A') :
    ((restrict ψ).obj X).ρ a = X.ρ (ψ a) :=
  rfl

/-- The constant series of the identity intertwines two equal series of endomorphisms. -/
theorem intertwines_const_id_of_eq {V : Type*} [AddCommGroup V] [Module k V]
    {a b : FormalSeries (Module.End k V)} (h : a = b) :
    Intertwines (FormalHom.const LinearMap.id) a b :=
  h ▸ intertwines_id a

/-- A topologically free module is isomorphic, by the identity, to the module with the same
constant terms and an action equal to its own. -/
noncomputable def isoMkOfEq (X : TopologicallyFreeModule k A)
    (ρ' : A →ₐ[k⟦X⟧] FormalSeries (Module.End k X.V)) (h : ∀ a, X.ρ a = ρ' a) :
    X ≅ ⟨X.V, ρ'⟩ where
  hom := ⟨FormalHom.const LinearMap.id, fun a => intertwines_const_id_of_eq (h a)⟩
  inv := ⟨FormalHom.const LinearMap.id, fun a => intertwines_const_id_of_eq (h a).symm⟩
  hom_inv_id := Subtype.ext (FormalHom.const_id_comp _)
  inv_hom_id := Subtype.ext (FormalHom.const_id_comp _)

section Monoidal

variable (ψ : A' →ₐ[k⟦X⟧] A) {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
  {Δ' : A' →ₐ[k⟦X⟧] completedTensor k A' A'}
  (hψΔ : ∀ x : A', completedTensorMap k ψ ψ (Δ' x) = Δ (ψ x))
  {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {ε' : A' →ₐ[k⟦X⟧] k⟦X⟧} (hψε : ∀ x : A', ε (ψ x) = ε' x)

include hψΔ in
/-- When `ψ` carries the coproduct of `A'` to that of `A`, the tensor product of two restricted
modules and the restriction of their tensor product have the same action. -/
theorem tensorObj_restrict_ρ (X Y : TopologicallyFreeModule k A) (a : A') :
    ((tensorObj Δ' ((restrict ψ).obj X) ((restrict ψ).obj Y)).ρ a :
        FormalSeries (Module.End k (X.V ⊗[k] Y.V))) =
      ((restrict ψ).obj (tensorObj Δ X Y)).ρ a :=
  (tensorObj_ρ_apply Δ' ((restrict ψ).obj X) ((restrict ψ).obj Y) a).trans
    ((tensorAction_restrict ψ X Y (Δ' a)).trans
      ((congrArg (tensorAction X Y) (hψΔ a)).trans
        ((tensorObj_ρ_apply Δ X Y (ψ a)).symm.trans
          (restrict_obj_ρ_apply ψ (tensorObj Δ X Y) a).symm)))

include hψε in
/-- When `ψ` carries the counit of `A'` to that of `A`, the unit module of `A'` and the
restriction of the unit module of `A` have the same action. -/
theorem unit_restrict_ρ (a : A') : (unit ε').ρ a = ((restrict ψ).obj (unit ε)).ρ a :=
  (congrArg (algebraMap k⟦X⟧ (FormalSeries (Module.End k k))) (hψε a)).symm

/-- The tensorator of the restriction functor, when `ψ` carries the coproduct of `A'` to that of
`A`: the identity of `(V ⊗ W)[[h]]`, an isomorphism from the tensor product of the restrictions
to the restriction of the tensor product. -/
noncomputable def restrictTensorIso (X Y : TopologicallyFreeModule k A) :
    tensorObj Δ' ((restrict ψ).obj X) ((restrict ψ).obj Y) ≅
      (restrict ψ).obj (tensorObj Δ X Y) :=
  isoMkOfEq (tensorObj Δ' ((restrict ψ).obj X) ((restrict ψ).obj Y))
    (((restrict ψ).obj (tensorObj Δ X Y)).ρ :
      A' →ₐ[k⟦X⟧] FormalSeries (Module.End k (X.V ⊗[k] Y.V)))
    (tensorObj_restrict_ρ ψ hψΔ X Y)

/-- The unit isomorphism of the restriction functor, when `ψ` carries the counit of `A'` to that
of `A`: the identity of `k[[h]]`. -/
noncomputable def restrictUnitIso : unit ε' ≅ (restrict ψ).obj (unit ε) :=
  isoMkOfEq (unit ε') ((restrict ψ).obj (unit ε)).ρ (unit_restrict_ρ ψ hψε)

/-- The tensorator of the restriction functor is natural in the first module. -/
theorem rTensorHom_comp_restrictTensorIso {X X' : TopologicallyFreeModule k A} (f : X ⟶ X')
    (Y : TopologicallyFreeModule k A) :
    rTensorHom Δ' ((restrict ψ).map f) ((restrict ψ).obj Y) ≫
        (restrictTensorIso ψ hψΔ X' Y).hom =
      (restrictTensorIso ψ hψΔ X Y).hom ≫ (restrict ψ).map (rTensorHom Δ f Y) := by
  apply Subtype.ext
  change FormalHom.comp
      (FormalHom.const (LinearMap.id : X'.V ⊗[k] Y.V →ₗ[k] X'.V ⊗[k] Y.V))
      (FormalHom.rTensor Y.V f.1) =
    FormalHom.comp (FormalHom.rTensor Y.V f.1)
      (FormalHom.const (LinearMap.id : X.V ⊗[k] Y.V →ₗ[k] X.V ⊗[k] Y.V))
  rw [FormalHom.const_id_comp, FormalHom.comp_const_id]

/-- The tensorator of the restriction functor is natural in the second module. -/
theorem lTensorHom_comp_restrictTensorIso (X : TopologicallyFreeModule k A)
    {Y Y' : TopologicallyFreeModule k A} (f : Y ⟶ Y') :
    lTensorHom Δ' ((restrict ψ).obj X) ((restrict ψ).map f) ≫
        (restrictTensorIso ψ hψΔ X Y').hom =
      (restrictTensorIso ψ hψΔ X Y).hom ≫ (restrict ψ).map (lTensorHom Δ X f) := by
  apply Subtype.ext
  change FormalHom.comp
      (FormalHom.const (LinearMap.id : X.V ⊗[k] Y'.V →ₗ[k] X.V ⊗[k] Y'.V))
      (FormalHom.lTensor X.V f.1) =
    FormalHom.comp (FormalHom.lTensor X.V f.1)
      (FormalHom.const (LinearMap.id : X.V ⊗[k] Y.V →ₗ[k] X.V ⊗[k] Y.V))
  rw [FormalHom.const_id_comp, FormalHom.comp_const_id]

/-- The tensorators of the restriction functor are compatible with any two morphisms, of
`A`-modules and of `A'`-modules, that are the reassociation of `k`-modules. -/
theorem restrictTensorIso_associativity (X Y Z : TopologicallyFreeModule k A)
    (α : tensorObj Δ (tensorObj Δ X Y) Z ⟶ tensorObj Δ X (tensorObj Δ Y Z))
    (hα : α.1 = FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)
    (α' : tensorObj Δ' (tensorObj Δ' ((restrict ψ).obj X) ((restrict ψ).obj Y))
        ((restrict ψ).obj Z) ⟶
      tensorObj Δ' ((restrict ψ).obj X) (tensorObj Δ' ((restrict ψ).obj Y) ((restrict ψ).obj Z)))
    (hα' : α'.1 = FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap) :
    rTensorHom Δ' (restrictTensorIso ψ hψΔ X Y).hom ((restrict ψ).obj Z) ≫
        (restrictTensorIso ψ hψΔ (tensorObj Δ X Y) Z).hom ≫ (restrict ψ).map α =
      α' ≫ lTensorHom Δ' ((restrict ψ).obj X) (restrictTensorIso ψ hψΔ Y Z).hom ≫
        (restrictTensorIso ψ hψΔ X (tensorObj Δ Y Z)).hom := by
  obtain ⟨a, ha⟩ := α
  obtain ⟨a', ha'⟩ := α'
  change a = _ at hα
  change a' = _ at hα'
  subst hα hα'
  apply Subtype.ext
  change FormalHom.comp
      (FormalHom.comp (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)
        (FormalHom.const
          (LinearMap.id : (X.V ⊗[k] Y.V) ⊗[k] Z.V →ₗ[k] (X.V ⊗[k] Y.V) ⊗[k] Z.V)))
      (FormalHom.rTensor Z.V
        (FormalHom.const (LinearMap.id : X.V ⊗[k] Y.V →ₗ[k] X.V ⊗[k] Y.V))) =
    FormalHom.comp
      (FormalHom.comp (FormalHom.const
          (LinearMap.id : X.V ⊗[k] (Y.V ⊗[k] Z.V) →ₗ[k] X.V ⊗[k] (Y.V ⊗[k] Z.V)))
        (FormalHom.lTensor X.V
          (FormalHom.const (LinearMap.id : Y.V ⊗[k] Z.V →ₗ[k] Y.V ⊗[k] Z.V))))
      (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)
  rw [FormalHom.rTensor_const_id, FormalHom.lTensor_const_id, FormalHom.comp_const_id,
    FormalHom.comp_const_id, FormalHom.const_id_comp, FormalHom.const_id_comp]

/-- The tensorator and the unit isomorphism of the restriction functor are compatible with any
two morphisms, of `A`-modules and of `A'`-modules, that are the identification of `k ⊗ V` with
`V`. -/
theorem restrictTensorIso_left_unitality (X : TopologicallyFreeModule k A)
    (l : tensorObj Δ (unit ε) X ⟶ X)
    (hl : l.1 = FormalHom.const (TensorProduct.lid k X.V).toLinearMap)
    (l' : tensorObj Δ' (unit ε') ((restrict ψ).obj X) ⟶ (restrict ψ).obj X)
    (hl' : l'.1 = FormalHom.const (TensorProduct.lid k X.V).toLinearMap) :
    l' = rTensorHom Δ' (restrictUnitIso ψ hψε).hom ((restrict ψ).obj X) ≫
      (restrictTensorIso ψ hψΔ (unit ε) X).hom ≫ (restrict ψ).map l := by
  obtain ⟨a, ha⟩ := l
  obtain ⟨a', ha'⟩ := l'
  change a = _ at hl
  change a' = _ at hl'
  subst hl hl'
  apply Subtype.ext
  change FormalHom.const (TensorProduct.lid k X.V).toLinearMap = FormalHom.comp
    (FormalHom.comp (FormalHom.const (TensorProduct.lid k X.V).toLinearMap)
      (FormalHom.const (LinearMap.id : k ⊗[k] X.V →ₗ[k] k ⊗[k] X.V)))
    (FormalHom.rTensor X.V (FormalHom.const (LinearMap.id : k →ₗ[k] k)))
  rw [FormalHom.rTensor_const_id, FormalHom.comp_const_id, FormalHom.comp_const_id]

/-- The tensorator and the unit isomorphism of the restriction functor are compatible with any
two morphisms, of `A`-modules and of `A'`-modules, that are the identification of `V ⊗ k` with
`V`. -/
theorem restrictTensorIso_right_unitality (X : TopologicallyFreeModule k A)
    (r : tensorObj Δ X (unit ε) ⟶ X)
    (hr : r.1 = FormalHom.const (TensorProduct.rid k X.V).toLinearMap)
    (r' : tensorObj Δ' ((restrict ψ).obj X) (unit ε') ⟶ (restrict ψ).obj X)
    (hr' : r'.1 = FormalHom.const (TensorProduct.rid k X.V).toLinearMap) :
    r' = lTensorHom Δ' ((restrict ψ).obj X) (restrictUnitIso ψ hψε).hom ≫
      (restrictTensorIso ψ hψΔ X (unit ε)).hom ≫ (restrict ψ).map r := by
  obtain ⟨a, ha⟩ := r
  obtain ⟨a', ha'⟩ := r'
  change a = _ at hr
  change a' = _ at hr'
  subst hr hr'
  apply Subtype.ext
  change FormalHom.const (TensorProduct.rid k X.V).toLinearMap = FormalHom.comp
    (FormalHom.comp (FormalHom.const (TensorProduct.rid k X.V).toLinearMap)
      (FormalHom.const (LinearMap.id : X.V ⊗[k] k →ₗ[k] X.V ⊗[k] k)))
    (FormalHom.lTensor X.V (FormalHom.const (LinearMap.id : k →ₗ[k] k)))
  rw [FormalHom.lTensor_const_id, FormalHom.comp_const_id, FormalHom.comp_const_id]

/-- The tensorators of the restriction functor carry the braiding of `R` on the `A`-modules to
the braiding of `R'` on the `A'`-modules, when `ψ ⊗̂ ψ` carries `R'` to `R`. -/
theorem restrictTensorIso_braided {R : completedTensor k A A} {R' : completedTensor k A' A'}
    (hψR : completedTensorMap k ψ ψ R' = R)
    (hRΔ : ∀ a : A, R * Δ a = completedTensorComm k A A (Δ a) * R)
    (hRΔ' : ∀ a : A', R' * Δ' a = completedTensorComm k A' A' (Δ' a) * R')
    (X Y : TopologicallyFreeModule k A) :
    (restrictTensorIso ψ hψΔ X Y).hom ≫ (restrict ψ).map (braidHom Δ R X Y) =
      braidHom Δ' R' ((restrict ψ).obj X) ((restrict ψ).obj Y) ≫
        (restrictTensorIso ψ hψΔ Y X).hom := by
  apply Subtype.ext
  change FormalHom.comp (FormalHom.comp
      (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
      (FormalHom.ofSeries (FormalSeries.toPowerSeries (tensorAction X Y (braidElement Δ R)))))
      (FormalHom.const (LinearMap.id : X.V ⊗[k] Y.V →ₗ[k] X.V ⊗[k] Y.V)) =
    FormalHom.comp (FormalHom.const (LinearMap.id : Y.V ⊗[k] X.V →ₗ[k] Y.V ⊗[k] X.V))
      (FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
        (FormalHom.ofSeries (FormalSeries.toPowerSeries
          (tensorAction ((restrict ψ).obj X) ((restrict ψ).obj Y) (braidElement Δ' R')))))
  rw [FormalHom.comp_const_id, FormalHom.const_id_comp, braidElement_of_forall Δ hRΔ,
    braidElement_of_forall Δ' hRΔ', tensorAction_restrict, hψR]
  rfl

end Monoidal

/-- **Restriction along an isomorphism of quasitriangular algebras is a braided monoidal
equivalence.**  Let `ψ : A' ≃ A` be an isomorphism of algebras over `k⟦X⟧` that carries a
coproduct `Δ'`, a counit `ε'` and an element `R'` of `A' ⊗̂ A'` to a coproduct `Δ`, a counit
`ε` and an element `R` of `A ⊗̂ A`, where `R Δ(a) = Δᵒᵖ(a) R` and `R' Δ'(a) = Δ'ᵒᵖ(a) R'`.
Then, for any braided monoidal structures whose data are those of `Δ`, `ε`, `R` on the
topologically free `A`-modules and those of `Δ'`, `ε'`, `R'` on the topologically free
`A'`-modules, restriction along `ψ` is a braided monoidal equivalence. -/
theorem exists_equivalence_braided_restrict (ψ : A' ≃ₐ[k⟦X⟧] A)
    {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {R : completedTensor k A A}
    {Δ' : A' →ₐ[k⟦X⟧] completedTensor k A' A'} {ε' : A' →ₐ[k⟦X⟧] k⟦X⟧}
    {R' : completedTensor k A' A'}
    (hψΔ : ∀ x : A', completedTensorMap k ψ.toAlgHom ψ.toAlgHom (Δ' x) = Δ (ψ x))
    (hψε : ∀ x : A', ε (ψ x) = ε' x)
    (hψR : completedTensorMap k ψ.toAlgHom ψ.toAlgHom R' = R)
    (hRΔ : ∀ a : A, R * Δ a = completedTensorComm k A A (Δ a) * R)
    (hRΔ' : ∀ a : A', R' * Δ' a = completedTensorComm k A' A' (Δ' a) * R')
    (hΔ : IsBialgebra k Δ ε) (hΔ' : IsBialgebra k Δ' ε')
    (M : MonoidalCategory (TopologicallyFreeModule k A))
    (B : @BraidedCategory (TopologicallyFreeModule k A) _ M)
    (hM : M.toMonoidalCategoryStruct = monoidalStruct hΔ)
    (hB : ∀ X Y : TopologicallyFreeModule k A,
      HEq (@BraidedCategory.braiding (TopologicallyFreeModule k A) _ M B X Y).hom
        (braidHom Δ R X Y))
    (M' : MonoidalCategory (TopologicallyFreeModule k A'))
    (B' : @BraidedCategory (TopologicallyFreeModule k A') _ M')
    (hM' : M'.toMonoidalCategoryStruct = monoidalStruct hΔ')
    (hB' : ∀ X Y : TopologicallyFreeModule k A',
      HEq (@BraidedCategory.braiding (TopologicallyFreeModule k A') _ M' B' X Y).hom
        (braidHom Δ' R' X Y)) :
    ∃ e : TopologicallyFreeModule k A ≌ TopologicallyFreeModule k A',
      Nonempty (@Functor.Braided (TopologicallyFreeModule k A) _ M B
        (TopologicallyFreeModule k A') _ M' B' e.functor) := by
  obtain @⟨S, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀⟩ := M
  obtain @⟨S', b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀⟩ := M'
  change S = _ at hM
  change S' = _ at hM'
  subst hM
  subst hM'
  let inst : MonoidalCategory (TopologicallyFreeModule k A) :=
    @MonoidalCategory.mk _ _ (monoidalStruct hΔ) a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀
  let inst' : MonoidalCategory (TopologicallyFreeModule k A') :=
    @MonoidalCategory.mk _ _ (monoidalStruct hΔ') b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀
  have := isEquivalence_restrict ψ
  refine ⟨(restrict ψ.toAlgHom).asEquivalence, ⟨?_⟩⟩
  exact
    { toMonoidal := Functor.CoreMonoidal.toMonoidal
        { εIso := restrictUnitIso ψ.toAlgHom hψε
          μIso := restrictTensorIso ψ.toAlgHom hψΔ
          μIso_hom_natural_left := fun f X' =>
            rTensorHom_comp_restrictTensorIso ψ.toAlgHom hψΔ f X'
          μIso_hom_natural_right := fun X' f =>
            lTensorHom_comp_restrictTensorIso ψ.toAlgHom hψΔ X' f
          associativity := fun X Y Z =>
            restrictTensorIso_associativity ψ.toAlgHom hψΔ X Y Z _ rfl _ rfl
          left_unitality := fun X =>
            restrictTensorIso_left_unitality ψ.toAlgHom hψΔ hψε X _ rfl _ rfl
          right_unitality := fun X =>
            restrictTensorIso_right_unitality ψ.toAlgHom hψΔ hψε X _ rfl _ rfl }
      braided := fun X Y =>
        (congrArg (fun b => (restrictTensorIso ψ.toAlgHom hψΔ X Y).hom ≫
          (restrict ψ.toAlgHom).map b) (eq_of_heq (hB X Y))).trans
          ((restrictTensorIso_braided ψ.toAlgHom hψΔ hψR hRΔ hRΔ' X Y).trans
            (congrArg (fun b => b ≫ (restrictTensorIso ψ.toAlgHom hψΔ Y X).hom)
              (eq_of_heq (hB' _ _)).symm)) }

end Hadic.TopologicallyFreeModule
