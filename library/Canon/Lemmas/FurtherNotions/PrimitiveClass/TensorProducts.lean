import Canon.Lemmas.FurtherNotions.PrimitiveClass.FiniteDual
import Canon.Lemmas.SatakeTheory.PinningPart2.ClassTransport
import Canon.Lemmas.FurtherNotions.PrimitiveClass.Slices

/-!
# Coproducts read on tensor products

Let a graded algebra act on a fibre functor through functionals on a group, over an equivalence with
the representations.  An element acts on the tensor products of objects as an element `t` of the
tensor square of the algebra exactly when its functional takes the values of `t` on products of
functions.

## Main results

* `FurtherNotions.PrimitiveClass.forall_app_μ_eq_iff`
-/

noncomputable section

universe w v u x

open CategoryTheory MonoidalCategory CategoryTheory.FibreFunctor HopfAlgebra SatakeTheory WithConv
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct DirectSum

namespace FurtherNotions.PrimitiveClass

variable {k : Type w} [Field k] {O : Type w} [CommRing O] [HopfAlgebra k O] {A : ℕ → Type x}
  [∀ a, AddCommGroup (A a)] [∀ a, Module k (A a)] [DirectSum.GRing A] [DirectSum.GAlgebra k A]
  {C : Type u} [Category.{v} C] {F : C ⥤ ModuleCat.{w} k} {S : FDComod k O ⥤ C}
  {β : S ⋙ F ≅ FDComod.forgetModule} {φ : (⨁ a, A a) →ₐ[k] WithConv (O →ₗ[k] k)}
  {N : (⨁ a, A a) →ₗ[k] (F ⟶ F)}
  (hφ : ∀ y V, FDComod.act (φ y).ofConv V = conjEnd F β (N y) V)

/-- The values of the endomorphisms on a vector. -/
def applyTo (N : (⨁ a, A a) →ₗ[k] (F ⟶ F)) {X : C} (u : F.obj X) : (⨁ a, A a) →ₗ[k] F.obj X where
  toFun y := ((N y).app X).hom u
  map_add' y z := by rw [map_add]; rfl
  map_smul' c y := by rw [map_smul]; rfl

include hφ in
/-- A functional of the values on a vector is the value at a matrix coefficient. -/
theorem comp_applyTo (V : FDComod k O) (ξ : V →ₗ[k] k) (u : F.obj (S.obj V)) :
    ξ ∘ₗ (overEquiv F β V).toLinearMap ∘ₗ applyTo N u =
      valueAt φ (FDComod.coeffMap V ξ (overEquiv F β V u)) := by
  refine LinearMap.ext fun y => ?_
  refine Eq.trans ?_ (FDComod.apply_act V ξ (φ y).ofConv _)
  rw [hφ, conjEnd_overEquiv]
  rfl

variable [MonoidalCategory C] [F.Monoidal] [S.Monoidal] [β.hom.IsMonoidal]

include hφ in
/-- **The coproduct on representations.** -/
theorem app_μ_eq_iff (V W : FDComod k O) (u : F.obj (S.obj V)) (v : F.obj (S.obj W)) (y : ⨁ a, A a)
    (t : (⨁ a, A a) ⊗[k] (⨁ a, A a)) :
    ((N y).app (S.obj V ⊗ S.obj W)).hom ((μ F _ _).hom (u ⊗ₜ[k] v)) =
        (μ F _ _).hom (TensorProduct.map (applyTo N u) (applyTo N v) t) ↔
      ∀ (ξ : V →ₗ[k] k) (θ : W →ₗ[k] k),
        valueAt φ (FDComod.coeffMap V ξ (overEquiv F β V u) *
            FDComod.coeffMap W θ (overEquiv F β W v)) y =
          LinearMap.mul' k k (TensorProduct.map
            (valueAt φ (FDComod.coeffMap V ξ (overEquiv F β V u)))
            (valueAt φ (FDComod.coeffMap W θ (overEquiv F β W v))) t) := by
  let o := overEquiv F β (V ⊗ W)
  let m : F.obj (S.obj V ⊗ S.obj W) →ₗ[k] F.obj (S.obj (V ⊗ W)) := (F.map (μ S V W)).hom
  have hm : Function.Injective m := (ModuleCat.mono_iff_injective (F.map (μ S V W))).1 inferInstance
  have hom (z : F.obj (S.obj V) ⊗[k] F.obj (S.obj W)) : o (m ((μ F _ _).hom z)) =
      TensorProduct.map (overEquiv F β V).toLinearMap (overEquiv F β W).toLinearMap z := by
    induction z with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | tmul a b => exact overEquiv_tensorImage F β V W a b
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have hN (z) : ((N y).app (S.obj (V ⊗ W))).hom (m z) = m (((N y).app _).hom z) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((N y).naturality (μ S V W))) z
  have h1 : o (m (((N y).app (S.obj V ⊗ S.obj W)).hom ((μ F _ _).hom (u ⊗ₜ[k] v)))) =
      FDComod.act (φ y).ofConv (V.tensorObj W) (overEquiv F β V u ⊗ₜ[k] overEquiv F β W v) := by
    rw [← hN, ← conjEnd_overEquiv, ← hφ, hom]
    rfl
  rw [← hm.eq_iff, ← o.injective.eq_iff, h1, hom]
  have h2 (ξ : V →ₗ[k] k) (θ : W →ₗ[k] k) : LinearMap.mul' k k (TensorProduct.map ξ θ
      (FDComod.act (φ y).ofConv (V.tensorObj W) (overEquiv F β V u ⊗ₜ[k] overEquiv F β W v))) =
        valueAt φ (FDComod.coeffMap V ξ (overEquiv F β V u) *
          FDComod.coeffMap W θ (overEquiv F β W v)) y := by
    refine (FDComod.apply_act (V.tensorObj W) (LinearMap.mul' k k ∘ₗ TensorProduct.map ξ θ)
      (φ y).ofConv _).trans ?_
    rw [coeffMap_tensorObj_tmul]
    rfl
  have h3 (ξ : V →ₗ[k] k) (θ : W →ₗ[k] k) : LinearMap.mul' k k (TensorProduct.map ξ θ
      (TensorProduct.map (overEquiv F β V).toLinearMap (overEquiv F β W).toLinearMap
        (TensorProduct.map (applyTo N u) (applyTo N v) t))) =
      LinearMap.mul' k k (TensorProduct.map
            (valueAt φ (FDComod.coeffMap V ξ (overEquiv F β V u)))
            (valueAt φ (FDComod.coeffMap W θ (overEquiv F β W v))) t) := by
    rw [← comp_applyTo hφ, ← comp_applyTo hφ, TensorProduct.map_comp, TensorProduct.map_comp]
    rfl
  refine ⟨fun h ξ θ => ?_, fun h => eq_of_forall_map_eq
    (f := fun ξ : V →ₗ[k] k => ξ) (g := fun θ : W →ₗ[k] k => θ)
    (fun v => (Module.forall_dual_apply_eq_zero_iff k v).1)
    (fun w => (Module.forall_dual_apply_eq_zero_iff k w).1) fun ξ θ => ?_⟩
  · rw [← h2, h, h3]
  · rw [h2, h, h3]

include hφ in
/-- **The coproduct on all objects is dual to the product of functions.** -/
theorem forall_app_μ_eq_iff [S.EssSurj] (y : ⨁ a, A a)
    (t : (⨁ a, A a) ⊗[k] (⨁ a, A a)) :
    (∀ (X Y : C) (u : F.obj X) (v : F.obj Y),
      ((N y).app (X ⊗ Y)).hom ((μ F X Y).hom (u ⊗ₜ[k] v)) =
        (μ F X Y).hom (TensorProduct.map (applyTo N u) (applyTo N v) t)) ↔
      ∀ c c' : O, valueAt φ (c * c') y =
        LinearMap.mul' k k (TensorProduct.map (valueAt φ c) (valueAt φ c') t) := by
  constructor
  · intro h c c'
    obtain ⟨V, ξ, v, rfl⟩ := exists_coeffMap_eq (k := k) c
    obtain ⟨W, θ, w, rfl⟩ := exists_coeffMap_eq (k := k) c'
    have h1 := (app_μ_eq_iff hφ V W ((overEquiv F β V).symm v) ((overEquiv F β W).symm w) y t).1
      (h _ _ _ _) ξ θ
    simpa only [LinearEquiv.apply_symm_apply] using h1
  · intro h X Y u v
    obtain ⟨V, ⟨i⟩⟩ : ∃ V, Nonempty (S.obj V ≅ X) := ⟨_, ⟨S.objObjPreimageIso X⟩⟩
    obtain ⟨W, ⟨j⟩⟩ : ∃ W, Nonempty (S.obj W ≅ Y) := ⟨_, ⟨S.objObjPreimageIso Y⟩⟩
    obtain ⟨u, rfl⟩ := (ModuleCat.epi_iff_surjective (F.map i.hom)).1 inferInstance u
    obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective (F.map j.hom)).1 inferInstance v
    have hN {Y Z : C} (f : Y ⟶ Z) (y : ⨁ a, A a) (x : F.obj Y) :
        ((N y).app Z).hom ((F.map f).hom x) = (F.map f).hom (((N y).app Y).hom x) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((N y).naturality f)) x
    have hμ (z : F.obj (S.obj V) ⊗[k] F.obj (S.obj W)) :
        (μ F X Y).hom (TensorProduct.map (F.map i.hom).hom (F.map j.hom).hom z) =
          (F.map (i.hom ⊗ₘ j.hom)).hom ((μ F _ _).hom z) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (μ_natural F i.hom j.hom)) z
    have ha {Y Z : C} (f : Y ⟶ Z) (x : F.obj Y) : applyTo N ((F.map f).hom x) =
        (F.map f).hom ∘ₗ applyTo N x := LinearMap.ext fun y => hN f y x
    rw [ha, ha, TensorProduct.map_comp, LinearMap.comp_apply, hμ,
      ← (app_μ_eq_iff hφ V W u v y t).2 fun ξ θ => h _ _, ← hN]
    exact congrArg _ (hμ (u ⊗ₜ v))

end FurtherNotions.PrimitiveClass
