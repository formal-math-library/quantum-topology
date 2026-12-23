/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.FibreFunctor.Elements
import Canon.Lemmas.LanglandsSatake.Fibre.TransportDegrees

/-!
# Degrees that add up to twists

When for any two objects of a class the products add degrees after a twist of the first factor,
also with the unit as second factor, the product with the unit shows that the twists keep the
degrees; being bijective they carry each part onto itself, so the products add degrees there, and
everywhere if every object is a sum of objects of the class.

## Main results

* `LanglandsSatake.twist_mem_part`, `LanglandsSatake.twist_symm_mem_part`: the twists keep degrees.
* `LanglandsSatake.isMonoidal_of_twisted`: the products add degrees.
-/

universe w v u t

open CategoryTheory MonoidalCategory
open CategoryTheory.FibreFunctor
open scoped TensorProduct

namespace LanglandsSatake

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (F : C ⥤ ModuleCat.{w} k) [F.Monoidal] {ι : Type t} [AddMonoid ι] (g : F.Grading ι)
  (hε : (Functor.LaxMonoidal.ε F).hom (1 : k) ∈ g.part (𝟙_ C) 0)
  {A : C} (θ : F.obj A ≃ₗ[k] F.obj A)
  (hμ : ∀ i j, ∀ x ∈ g.part A i, ∀ y ∈ g.part (𝟙_ C) j,
    (Functor.LaxMonoidal.μ F A (𝟙_ C)).hom (θ x ⊗ₜ[k] y) ∈ g.part (A ⊗ 𝟙_ C) (i + j))

include hε hμ in
/-- **A twist keeps degrees** when the twisted product with the unit adds them. -/
theorem twist_mem_part {i : ι} {x : F.obj A} (hx : x ∈ g.part A i) : θ x ∈ g.part A i := by
  have h := g.map_mem (ρ_ A).hom (hμ i 0 x hx _ hε)
  rw [add_zero] at h
  exact map_rightUnitor_tensorImage F A (θ x) ▸ h

include hε hμ in
/-- The inverse of such a twist keeps degrees. -/
theorem twist_symm_mem_part {i : ι} {x : F.obj A} (hx : x ∈ g.part A i) :
    θ.symm x ∈ g.part A i :=
  mem_part_of_map_mem (j := θ.toLinearMap) θ.injective (g.iSup_eq_top A) (g.independent A)
    (fun _ _ hu => twist_mem_part F g hε θ hμ hu) (by simpa using hx)

omit θ hμ in
include hε in
/-- **The products add degrees**, when they do for objects of the class after a twist of the first
factor, the same for the unit as second factor, and every object is a sum of objects of the
class. -/
theorem isMonoidal_of_twisted (Q : C → Prop)
    (hμ : ∀ A B : C, Q A → Q B → ∃ θ : F.obj A ≃ₗ[k] F.obj A, ∀ D, (D = B ∨ D = 𝟙_ C) →
      ∀ i j, ∀ x ∈ g.part A i, ∀ y ∈ g.part D j,
        (Functor.LaxMonoidal.μ F A D).hom (θ x ⊗ₜ[k] y) ∈ g.part (A ⊗ D) (i + j))
    (hsum : ∀ A : C, ∃ (n : ℕ) (A' : Fin n → C) (u : ∀ p, A' p ⟶ A) (v : ∀ p, A ⟶ A' p),
      (∀ p, Q (A' p)) ∧ ∀ x, ∑ p, (F.map (u p)).hom ((F.map (v p)).hom x) = x) :
    g.IsMonoidal where
  ε_mem := hε
  μ_mem {A B i j x y} hx hy := by
    obtain ⟨n, A', u, v, hA', hu⟩ := hsum A
    obtain ⟨m, B', s, r, hB', hs⟩ := hsum B
    rw [← hu x, ← hs y]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
    refine Submodule.sum_mem _ fun q _ => Submodule.sum_mem _ fun p _ => ?_
    obtain ⟨θ, hθ⟩ := hμ (A' p) (B' q) (hA' p) (hB' q)
    have h := g.map_mem (u p ▷ B' q) (hθ (B' q) (Or.inl rfl) i j _
      (twist_symm_mem_part F g hε θ (hθ _ (Or.inr rfl)) (g.map_mem (v p) hx)) _
      (g.map_mem (r q) hy))
    rw [LinearEquiv.apply_symm_apply, ← tensorImage_apply, map_whiskerRight_tensorImage] at h
    have h' := g.map_mem (A ◁ s q) h
    rwa [map_whiskerLeft_tensorImage, tensorImage_apply] at h'

end LanglandsSatake
