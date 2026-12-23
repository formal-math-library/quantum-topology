/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.Monoidal.FibreFunctor
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The monoidal structure on cohomology from transports

On a monoidal category, linear equivalences `F A ⊗ F B ≃ F (A ⊗ B)` natural in each argument, with
the associativity and unit equations on elements, make a functor `F` to modules monoidal with
these products. Degrees add in a coarser grading once they add in a finer one.

## Main results

* `LanglandsSatake.exists_monoidal_of_transports`: the monoidal structure.
* `LanglandsSatake.grading_isMonoidal_of_coarsening`: additivity of the coarser grading.
-/

noncomputable section

universe u v w

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace LanglandsSatake

variable {k : Type u} [CommRing k] {C : Type w} [Category.{v} C] [MonoidalCategory C]
  {F : C ⥤ ModuleCat.{u} k}

/-- **Natural transports with the associativity and unit equations make `F` monoidal**, its
product being given by them and its unit by `ε 1`. -/
theorem exists_monoidal_of_transports
    (μ : ∀ A B : C, (F.obj A ⊗[k] F.obj B) ≃ₗ[k] F.obj (A ⊗ B)) (ε : k ≃ₗ[k] F.obj (𝟙_ C))
    (hl : ∀ {A A' : C} (f : A ⟶ A') (B : C) (x : F.obj A) (y : F.obj B),
      (F.map (f ▷ B)).hom (μ A B (x ⊗ₜ y)) = μ A' B ((F.map f).hom x ⊗ₜ y))
    (hr : ∀ (A : C) {B B' : C} (g : B ⟶ B') (x : F.obj A) (y : F.obj B),
      (F.map (A ◁ g)).hom (μ A B (x ⊗ₜ y)) = μ A B' (x ⊗ₜ (F.map g).hom y))
    (ha : ∀ (A B D : C) (x : F.obj A) (y : F.obj B) (z : F.obj D),
      (F.map (α_ A B D).hom).hom (μ (A ⊗ B) D (μ A B (x ⊗ₜ y) ⊗ₜ z)) =
        μ A (B ⊗ D) (x ⊗ₜ μ B D (y ⊗ₜ z)))
    (hlu : ∀ (A : C) (x : F.obj A), (F.map (λ_ A).hom).hom (μ (𝟙_ C) A (ε 1 ⊗ₜ x)) = x)
    (hru : ∀ (A : C) (x : F.obj A), (F.map (ρ_ A).hom).hom (μ A (𝟙_ C) (x ⊗ₜ ε 1)) = x) :
    ∃ M : F.Monoidal,
      (∀ (A B : C) (x : F.obj A) (y : F.obj B),
        (M.toLaxMonoidal.μ A B).hom (x ⊗ₜ y) = μ A B (x ⊗ₜ y)) ∧
      M.toLaxMonoidal.ε.hom (1 : k) = ε 1 := by
  let D : F.CoreMonoidal :=
    { εIso := ε.toModuleIso
      μIso := fun A B => (μ A B).toModuleIso
      μIso_hom_natural_left := fun {A A'} f B =>
        ModuleCat.MonoidalCategory.tensor_ext fun x y => (hl f B x y).symm
      μIso_hom_natural_right := fun {B B'} A g =>
        ModuleCat.MonoidalCategory.tensor_ext fun x y => (hr A g x y).symm
      associativity := fun A B D => ModuleCat.MonoidalCategory.tensor_ext₃' fun x y z => ha A B D x y z
      left_unitality := fun A => ModuleCat.MonoidalCategory.tensor_ext fun c x => ?_
      right_unitality := fun A => ModuleCat.MonoidalCategory.tensor_ext fun x c => ?_ }
  · exact ⟨D.toMonoidal, fun A B x y => rfl, rfl⟩
  · change c • x = (F.map (λ_ A).hom).hom (μ (𝟙_ C) A (ε c ⊗ₜ x))
    rw [show ε c = c • ε 1 by rw [← map_smul, smul_eq_mul, mul_one], ← TensorProduct.smul_tmul',
      map_smul, map_smul, hlu]
  · change c • x = (F.map (ρ_ A).hom).hom (μ A (𝟙_ C) (x ⊗ₜ ε c))
    rw [show ε c = c • ε 1 by rw [← map_smul, smul_eq_mul, mul_one], TensorProduct.tmul_smul,
      map_smul, map_smul, hru]

variable [F.Monoidal] {ι κ : Type*} [AddMonoid ι] [AddMonoid κ]

/-- Degrees add in a coarser grading once they add in a finer one. -/
theorem grading_isMonoidal_of_coarsening {g : F.Grading ι} {h : F.Grading κ} (f : ι →+ κ)
    (hgh : ∀ A j, h.part A j = ⨆ (i : ι) (_ : f i = j), g.part A i) (hg : g.IsMonoidal) :
    h.IsMonoidal where
  ε_mem := by
    rw [hgh]
    exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (map_zero f) hg.ε_mem)
  μ_mem {A B i j x y} hx hy := by
    let b : F.obj A →ₗ[k] F.obj B →ₗ[k] F.obj (A ⊗ B) :=
      (TensorProduct.mk k (F.obj A) (F.obj B)).compr₂ (Functor.LaxMonoidal.μ F A B).hom
    suffices Submodule.map₂ b (h.part A i) (h.part B j) ≤ h.part (A ⊗ B) (i + j) from
      this (Submodule.apply_mem_map₂ b hx hy)
    simp only [hgh, Submodule.map₂_iSup_left, Submodule.map₂_iSup_right]
    refine iSup₂_le fun c hc => iSup₂_le fun a ha => Submodule.map₂_le.2 fun x hx y hy => ?_
    exact Submodule.mem_iSup_of_mem (a + c)
      (Submodule.mem_iSup_of_mem (by rw [map_add, ha, hc]) (hg.μ_mem hx hy))

end LanglandsSatake

end
