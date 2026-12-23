/-
Zigzag identities in categories of vector spaces.
-/
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Zigzag identities of vector spaces

One zigzag identity for a vector in `V ⊗ V'` and a pairing of `V'` with `V` makes `V`
finite-dimensional, lets the pairing separate its vectors, and makes the closed composite the
dimension of `V`.  Monoidal functors keep such identities.

## Main results

* `FurtherTheory.GraphTheory.map_zigzag`
* `FurtherTheory.GraphTheory.finite_of_zigzag`
* `FurtherTheory.GraphTheory.trace_of_zigzag`
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

noncomputable section
universe w

namespace FurtherTheory.GraphTheory

section Functor

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞] [Category* 𝒟] [MonoidalCategory 𝒟]

/-- A monoidal functor keeps a zigzag identity. -/
theorem map_zigzag (F : 𝒞 ⥤ 𝒟) [F.Monoidal] {X Y : 𝒞} (a : 𝟙_ 𝒞 ⟶ X ⊗ Y) (b : Y ⊗ X ⟶ 𝟙_ 𝒞)
    (h : a ▷ X ≫ (α_ X Y X).hom ≫ X ◁ b = (λ_ X).hom ≫ (ρ_ X).inv) :
    (ε F ≫ F.map a ≫ δ F X Y) ▷ F.obj X ≫ (α_ (F.obj X) (F.obj Y) (F.obj X)).hom ≫
      F.obj X ◁ (μ F Y X ≫ F.map b ≫ η F) = (λ_ (F.obj X)).hom ≫ (ρ_ (F.obj X)).inv := by
  have h := congrArg F.map h
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_rightUnitor_inv, Category.assoc,
    Functor.Monoidal.μ_δ_assoc] at h
  rw [cancel_epi] at h
  simp only [← Category.assoc] at h
  rw [cancel_mono] at h
  simp only [Category.assoc] at h
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h]
  simp

end Functor

section Linear

variable {k : Type w} [Field k] {V V' : ModuleCat.{w} k} {a : 𝟙_ (ModuleCat.{w} k) ⟶ V ⊗ V'}
  {b : V' ⊗ V ⟶ 𝟙_ (ModuleCat.{w} k)}

/-- A zigzag identity writes every vector as a combination of finitely many. -/
theorem exists_expansion
    (h : a ▷ V ≫ (α_ V V' V).hom ≫ V ◁ b = (λ_ V).hom ≫ (ρ_ V).inv) :
    ∃ F : Finset (V × V'), a.hom (1 : k) = ∑ i ∈ F, i.1 ⊗ₜ[k] i.2 ∧
      ∀ x : V, x = ∑ i ∈ F, (b.hom (i.2 ⊗ₜ[k] x) : k) • i.1 := by
  obtain ⟨F, hF⟩ := TensorProduct.exists_finset (a.hom (1 : k))
  refine ⟨F, hF, fun x => ?_⟩
  have hx := congrArg (fun f : 𝟙_ (ModuleCat.{w} k) ⊗ V ⟶ V ⊗ 𝟙_ (ModuleCat.{w} k) =>
    (ρ_ V).hom.hom (f.hom ((1 : k) ⊗ₜ[k] x))) h
  have hr : (ρ_ V).hom.hom (((λ_ V).hom ≫ (ρ_ V).inv).hom ((1 : k) ⊗ₜ[k] x)) = x := by
    refine (congrArg (fun f : 𝟙_ (ModuleCat.{w} k) ⊗ V ⟶ V => f.hom ((1 : k) ⊗ₜ[k] x))
      (show ((λ_ V).hom ≫ (ρ_ V).inv) ≫ (ρ_ V).hom = (λ_ V).hom by simp)).trans ?_
    exact (ModuleCat.MonoidalCategory.leftUnitor_hom_apply (1 : k) x).trans (one_smul k x)
  refine hr.symm.trans (hx.symm.trans ?_)
  show (ρ_ V).hom.hom ((V ◁ b).hom ((α_ V V' V).hom.hom (a.hom (1 : k) ⊗ₜ[k] x))) = _
  rw [hF, TensorProduct.sum_tmul]
  simp only [_root_.map_sum]
  exact Finset.sum_congr rfl fun i _ => ModuleCat.MonoidalCategory.rightUnitor_hom_apply _ _

/-- A space with a zigzag identity has finite dimension. -/
theorem finite_of_zigzag (h : a ▷ V ≫ (α_ V V' V).hom ≫ V ◁ b = (λ_ V).hom ≫ (ρ_ V).inv) :
    Module.Finite k V := by
  classical
  obtain ⟨F, -, hF⟩ := exists_expansion h
  refine ⟨F.image Prod.fst, eq_top_iff.2 fun x _ => ?_⟩
  rw [hF x]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_image_of_mem Prod.fst hi))

/-- In a zigzag identity only zero is killed by all vectors of the other space. -/
theorem eq_zero_of_zigzag (h : a ▷ V ≫ (α_ V V' V).hom ≫ V ◁ b = (λ_ V).hom ≫ (ρ_ V).inv)
    {x : V} (hx : ∀ y : V', b.hom (y ⊗ₜ[k] x) = (0 : k)) : x = 0 := by
  obtain ⟨F, -, hF⟩ := exists_expansion h
  rw [hF x]
  exact Finset.sum_eq_zero fun i _ => by rw [hx, zero_smul]

/-- The closed zigzag is the dimension. -/
theorem trace_of_zigzag (h : a ▷ V ≫ (α_ V V' V).hom ≫ V ◁ b = (λ_ V).hom ≫ (ρ_ V).inv) :
    (a ≫ (β_ V V').hom ≫ b).hom (1 : k) = (Module.finrank k V : k) := by
  have := finite_of_zigzag h
  obtain ⟨F, ha, hF⟩ := exists_expansion h
  let f : V' → V →ₗ[k] k := fun y => b.hom ∘ₗ TensorProduct.mk k V' V y
  have hid : (LinearMap.id : V →ₗ[k] V) = ∑ i ∈ F, (f i.2).smulRight i.1 := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply]
    exact hF x
  rw [← LinearMap.trace_id, hid, _root_.map_sum]
  simp only [LinearMap.trace_smulRight]
  show b.hom ((β_ V V').hom.hom (a.hom (1 : k))) = _
  rw [ha]
  simp only [_root_.map_sum]
  rfl

end Linear

end FurtherTheory.GraphTheory

end
