/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.CupProduct.UnitClasses
import Mathlib.CategoryTheory.Triangulated.TriangleShift

/-!
# Natural maps of a degree commute with classes

Let `H` be a triangulated functor of derived categories and `δ` a family of maps `H M ⟶ M⟦d⟧`,
natural in the modules `M`. Then `δ` commutes with the connecting map of a short exact sequence up
to `(-1)^d`, as soon as there are no maps from the shifted value at the first module to the last
one.

## Main results

* `LanglandsSatake.map_singleδ_comp_shifted`: short exact sequences.
* `LanglandsSatake.map_hom_comp_shifted`: classes.
-/

noncomputable section

universe w w' v u

open CategoryTheory Category Limits Pretriangulated DerivedCategory Abelian

namespace LanglandsSatake

section Units

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] {X Y Z : C} {a b c : ℤ}

/-- Composition of shifted maps respects signs on the right. -/
theorem shiftedHom_comp_units_smul (ε : ℤˣ) (f : ShiftedHom X Y a) (g : ShiftedHom Y Z b)
    (h : b + a = c) : f.comp (ε • g) h = ε • f.comp g h := by
  obtain rfl | rfl := Int.units_eq_one_or ε <;> simp [Units.smul_def]

omit [∀ n : ℤ, (shiftFunctor C n).Additive] in
/-- Composition of shifted maps respects signs on the left. -/
theorem units_smul_shiftedHom_comp (ε : ℤˣ) (f : ShiftedHom X Y a) (g : ShiftedHom Y Z b)
    (h : b + a = c) : (ε • f).comp g h = ε • f.comp g h := by
  obtain rfl | rfl := Int.units_eq_one_or ε <;> simp [Units.smul_def]

end Units

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  (H : DerivedCategory A ⥤ DerivedCategory A) [H.CommShift ℤ] [H.IsTriangulated] {d : ℤ}
  (δ : ∀ M, ShiftedHom (H.obj ((singleFunctor A 0).obj M)) ((singleFunctor A 0).obj M) d)
  (hδ : ∀ {M N} (f : M ⟶ N), H.map ((singleFunctor A 0).map f) ≫ δ N =
    δ M ≫ ((singleFunctor A 0).map f)⟦d⟧' )

include hδ

/-- Natural maps of degree `d` commute with the connecting map of a short exact sequence up to
`(-1)^d`. -/
theorem map_singleδ_comp_shifted {S : ShortComplex A} (hS : S.ShortExact)
    (h₀ : ∀ φ : (H.obj ((singleFunctor A 0).obj S.X₁))⟦(1 : ℤ)⟧ ⟶
      ((singleFunctor A 0).obj S.X₃)⟦d⟧, φ = 0) {m : ℤ} (hm : d + 1 = m) :
    (ShiftedHom.map hS.singleδ H).comp (δ S.X₁) hm =
      d.negOnePow • (δ S.X₃).comp hS.singleδ ((add_comm 1 d).trans hm) := by
  obtain ⟨c₀, hc₂, hc₃⟩ := complete_distinguished_triangle_morphism _ _
    (H.map_distinguished _ hS.singleTriangle_distinguished)
    (Triangle.shift_distinguished _ hS.singleTriangle_distinguished d)
    (δ S.X₁) (d.negOnePow • δ S.X₂) (by
      refine (Linear.comp_units_smul _ _ _).trans (Eq.trans ?_ (Linear.comp_units_smul _ _ _).symm)
      exact congrArg _ (hδ S.f))
  let c : H.obj ((singleFunctor A 0).obj S.X₃) ⟶ ((singleFunctor A 0).obj S.X₃)⟦d⟧ := c₀
  have hc : c = δ S.X₃ := by
    refine sub_eq_zero.1 ?_
    have h0 : H.map ((singleFunctor A 0).map S.g) ≫ (c - δ S.X₃) = 0 := by
      rw [Preadditive.comp_sub, sub_eq_zero]
      refine hc₂.trans (Eq.trans ?_ (hδ S.g).symm)
      change (d.negOnePow • δ S.X₂) ≫ (d.negOnePow • ((singleFunctor A 0).map S.g)⟦d⟧' ) = _
      rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul]
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _
      (H.map_distinguished _ hS.singleTriangle_distinguished) (c - δ S.X₃) h0
    rw [hg, h₀ g]
    exact comp_zero
  have h : ShiftedHom.map hS.singleδ H ≫ (δ S.X₁)⟦(1 : ℤ)⟧' = d.negOnePow • δ S.X₃ ≫
      hS.singleδ⟦d⟧' ≫ (shiftFunctorComm _ 1 d).hom.app _ := by
    rw [← hc]
    exact hc₃.trans (Linear.comp_units_smul _ _ _)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (shiftFunctorAdd' (DerivedCategory A) d 1 m hm).inv.app _) h).trans ?_)
  simp only [shiftFunctorComm_eq _ 1 d m ((add_comm 1 d).trans hm), Linear.units_smul_comp]
  simp [ShiftedHom.comp]

/-- **Natural maps of degree `d` commute with classes** up to the sign of the degrees, as soon as
every object is a quotient of one of a class of objects, closed under kernels of epimorphisms, and
the shifted values have no maps to the objects of this class. -/
theorem map_hom_comp_shifted [HasExt.{w'} A] {P : ObjectProperty A}
    (hker : ∀ {S : ShortComplex A}, S.ShortExact → P S.X₂ → P S.X₃ → P S.X₁)
    (hepi : ∀ M, ∃ (Q : A) (π : Q ⟶ M), Epi π ∧ P Q)
    (h₀ : ∀ {M N}, P N → ∀ φ : (H.obj ((singleFunctor A 0).obj M))⟦(1 : ℤ)⟧ ⟶
      ((singleFunctor A 0).obj N)⟦d⟧, φ = 0) {a : ℕ} {M N : A} (hM : P M) (c : Ext.{w'} M N a)
    {m : ℤ} (hm : d + a = m) :
    (ShiftedHom.map c.hom H).comp (δ N) hm =
      (a * d).negOnePow • (δ M).comp c.hom ((add_comm _ d).trans hm) := by
  induction a generalizing M m with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective M N).2 c
    obtain rfl : d = m := by simpa using hm
    rw [Ext.mk₀_hom, ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, hδ]
    simp
  | succ a ih =>
    obtain ⟨K, Q, i, p, w, hS, e, hQ, rfl⟩ := exists_extClass_comp hepi c
    have hK : P K := hker hS hQ hM
    have h₁ := map_singleδ_comp_shifted H δ hδ hS (h₀ hM) (m := d + 1) rfl
    have h₂ := ih hK e (m := d + a) rfl
    rw [Ext.comp_hom, ShiftedHom.map_comp, hS.extClass_hom,
      ShiftedHom.comp_assoc _ _ _ _ (rfl : d + (a : ℤ) = _) (by push_cast at hm; omega), h₂]
    have h₃ := ShiftedHom.comp_assoc (δ M) hS.singleδ e.hom (add_comm 1 d)
      (rfl : (a : ℤ) + 1 = _) (a := m) (by push_cast at hm; omega)
    rw [shiftedHom_comp_units_smul, ← ShiftedHom.comp_assoc _ _ _ (rfl : d + (1 : ℤ) = _) _
      (by push_cast at hm; omega), h₁, units_smul_shiftedHom_comp, smul_smul, ← Int.negOnePow_add,
      show (a : ℤ) * d + d = ((a + 1 : ℕ) : ℤ) * d by push_cast; ring]
    exact congrArg _ h₃

end LanglandsSatake

end
