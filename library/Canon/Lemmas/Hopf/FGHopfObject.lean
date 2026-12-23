/-
Hopf objects of finite-dimensional vector spaces are finite-dimensional Hopf algebras.
-/
import Canon.Hopf.FGObject

/-!
# Hopf objects of finite-dimensional vector spaces

A Hopf object of the category of finite-dimensional vector spaces over a field `k` is the Hopf
object of a Hopf algebra: its maps are the product, the unit, the coproduct, the counit and the
antipode of a Hopf algebra on its vector space.

## Main results

* `Hopf.exists_fgObject_eq`: every Hopf object of `FGModuleCat k` is one of `Hopf.fgObject`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj TensorProduct

universe u

namespace Hopf

namespace OfObject

variable {k : Type u} [Field k] (X : FGModuleCat.{u} k) [HopfObj X]

/-- The product of a Hopf object, as a bilinear map on its elements. -/
noncomputable abbrev mul : X →ₗ[k] X →ₗ[k] X :=
  TensorProduct.curry (μ[X] : X ⊗ X ⟶ X).hom.hom

/-- The ring of a Hopf object. -/
noncomputable abbrev ring : Ring X where
  __ := (inferInstance : AddCommGroup X)
  mul a b := mul X a b
  one := (η[X] : 𝟙_ _ ⟶ X).hom.hom (1 : k)
  left_distrib a b c := (mul X a).map_add b c
  right_distrib a b c := LinearMap.map_add₂ (mul X) a b c
  zero_mul a := LinearMap.map_zero₂ (mul X) a
  mul_zero a := (mul X a).map_zero
  mul_assoc a b c := LinearMap.congr_fun (congrArg (fun f => f.hom.hom) (MonObj.mul_assoc X))
    ((a ⊗ₜ[k] b) ⊗ₜ[k] c)
  one_mul a := (LinearMap.congr_fun (congrArg (fun f => f.hom.hom) (MonObj.one_mul X))
    ((1 : k) ⊗ₜ[k] a)).trans (one_smul k a)
  mul_one a := (LinearMap.congr_fun (congrArg (fun f => f.hom.hom) (MonObj.mul_one X))
    (a ⊗ₜ[k] (1 : k))).trans (one_smul k a)

attribute [local instance] ring

/-- The algebra of a Hopf object. -/
noncomputable abbrev algebra : Algebra k X :=
  Algebra.ofModule (fun r x y => LinearMap.map_smul₂ (mul X) r x y)
    fun r x y => (mul X x).map_smul r y

attribute [local instance] algebra

/-- The coalgebra of a Hopf object. -/
noncomputable abbrev coalgebra : Coalgebra k X where
  comul := (Δ[X] : X ⟶ X ⊗ X).hom.hom
  counit := (ε[X] : X ⟶ 𝟙_ _).hom.hom
  coassoc := (congrArg (fun f => f.hom.hom) (ComonObj.comul_assoc X)).symm
  rTensor_counit_comp_comul := congrArg (fun f => f.hom.hom) (ComonObj.counit_comul X)
  lTensor_counit_comp_comul := congrArg (fun f => f.hom.hom) (ComonObj.comul_counit X)

attribute [local instance] coalgebra

theorem mul'_eq : LinearMap.mul' k X = (μ[X] : X ⊗ X ⟶ X).hom.hom :=
  TensorProduct.ext' fun _ _ => rfl

theorem linearMap_eq : Algebra.linearMap k X = (η[X] : 𝟙_ _ ⟶ X).hom.hom :=
  LinearMap.ext_ring (one_smul k _)

/-- The Hopf algebra of a Hopf object. -/
noncomputable abbrev hopfAlgebra : HopfAlgebra k X where
  counit_one :=
    LinearMap.congr_fun (congrArg (fun f => f.hom.hom) (BimonObj.one_counit X)) (1 : k)
  comul_one := LinearMap.congr_fun (congrArg (fun f => f.hom.hom) (BimonObj.one_comul X)) (1 : k)
  mul_compr₂_counit := LinearMap.ext₂ fun a b =>
    LinearMap.congr_fun (congrArg (fun f => f.hom.hom) (BimonObj.mul_counit X)) (a ⊗ₜ[k] b)
  mul_compr₂_comul := LinearMap.ext₂ fun a b => by
    refine (LinearMap.congr_fun (congrArg (fun f => f.hom.hom) (BimonObj.mul_comul X))
      (a ⊗ₜ[k] b)).trans ?_
    change TensorProduct.map (μ[X] : X ⊗ X ⟶ X).hom.hom (μ[X] : X ⊗ X ⟶ X).hom.hom
      ((tensorμ X.obj X.obj X.obj X.obj).hom (Coalgebra.comul a ⊗ₜ[k] Coalgebra.comul b)) = _
    rw [ModuleCat.MonoidalCategory.tensorμ_eq_tensorTensorTensorComm, ← mul'_eq]
    exact (LinearMap.congr_fun (LinearMap.mul'_tensor (R := k) (A := X) (B := X))
      (Coalgebra.comul a ⊗ₜ Coalgebra.comul b)).symm
  antipode := (𝒮[X] : X ⟶ X).hom.hom
  mul_antipode_rTensor_comul := by
    rw [mul'_eq, linearMap_eq]
    exact congrArg (fun f => f.hom.hom) (HopfObj.antipode_left X)
  mul_antipode_lTensor_comul := by
    rw [mul'_eq, linearMap_eq]
    exact congrArg (fun f => f.hom.hom) (HopfObj.antipode_right X)

end OfObject

/-- Two structures of a Hopf object are equal if they have the same maps. -/
theorem hopfObj_ext {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {X : C}
    {h h' : HopfObj X} (hμ : h.mul = h'.mul) (hη : h.one = h'.one) (hΔ : h.comul = h'.comul)
    (hε : h.counit = h'.counit) (hS : h.antipode = h'.antipode) : h = h' := by
  obtain @⟨@⟨⟨_, _⟩, ⟨_, _⟩, _, _, _, _⟩, _, _, _⟩ := h
  obtain @⟨@⟨⟨_, _⟩, ⟨_, _⟩, _, _, _, _⟩, _, _, _⟩ := h'
  cases hμ
  cases hη
  cases hΔ
  cases hε
  cases hS
  rfl

/-- **Every Hopf object of the category of finite-dimensional vector spaces is the one of a
finite-dimensional Hopf algebra.** -/
theorem exists_fgObject_eq {k : Type u} [Field k] (H : CategoryTheory.Hopf (FGModuleCat.{u} k)) :
    ∃ (A : Type u) (_ : Ring A) (_ : HopfAlgebra k A) (_ : Module.Finite k A),
      fgObject k A = H := by
  obtain @⟨X, h⟩ := H
  let := OfObject.ring X
  let := OfObject.hopfAlgebra X
  have : Module.Finite k X := X.property
  exact ⟨X, _, _, _, congrArg (@CategoryTheory.Hopf.mk _ _ _ _ X) (hopfObj_ext
    (h := (fgObject k X).hopf) (h' := h) (FGModuleCat.hom_ext (OfObject.mul'_eq X))
    (FGModuleCat.hom_ext (OfObject.linearMap_eq X)) rfl rfl rfl)⟩

end Hopf
