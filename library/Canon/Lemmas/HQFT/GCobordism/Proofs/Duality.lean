/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.GCobordism.Proofs.Relations
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.Contraction

/-!
# Duals of `G`-surfaces

A `G`-surface has the opposite `G`-surface as a dual in the category `Cob^G`.  Hence a monoidal
functor to modules takes it to a finitely generated projective module.

## Main results

* `HQFT.GCob.exists_snake`: the dual.
* `HQFT.GCob.finite_projective_obj`: the modules.
-/

open Set CategoryTheory MonoidalCategory ComplementaryLemmas FieldTheoryResults.HQFTUnique

universe v w w'

noncomputable section

open TensorProduct in
/-- A module with a dual on one side is finitely generated and projective. -/
theorem _root_.ModuleCat.finite_projective_of_snake {k : Type w} [CommRing k]
    {V W : ModuleCat.{w} k} (c : 𝟙_ (ModuleCat.{w} k) ⟶ W ⊗ V) (e : V ⊗ W ⟶ 𝟙_ (ModuleCat.{w} k))
    (h : V ◁ c ≫ (α_ V W V).inv ≫ e ▷ V = (ρ_ V).hom ≫ (λ_ V).inv) :
    Module.Finite k V ∧ Module.Projective k V := by
  let e' : W →ₗ[k] Module.Dual k V := (TensorProduct.curry e.hom).flip
  have key (t : W ⊗[k] V) (v : V) : dualTensorHom k V V (e'.rTensor V t) v =
      TensorProduct.lid k V (LinearMap.rTensor V e.hom
        ((TensorProduct.assoc k V W V).symm (v ⊗ₜ t))) := by
    induction t with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy, LinearMap.add_apply]
    | tmul x y => simp [e']
  have h' : (1 : Module.End k V) ∈ LinearMap.range (dualTensorHom k V V) :=
    ⟨e'.rTensor V (c.hom (1 : k)), LinearMap.ext fun v => by
      have h₁ : LinearMap.rTensor V e.hom ((TensorProduct.assoc k V W V).symm
          (v ⊗ₜ c.hom (1 : k))) = (1 : k) ⊗ₜ[k] ((1 : k) • v) :=
        congrArg (fun f => f.hom (v ⊗ₜ[k] (1 : k))) h
      rw [key, h₁]
      simp⟩
  exact ⟨.of_one_mem_range_dualTensorHom h', .of_one_mem_range_dualTensorHom h'⟩

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal in
/-- A monoidal functor takes maps that cancel to maps that cancel. -/
theorem _root_.CategoryTheory.Functor.map_snake {C D : Type*} [Category* C] [MonoidalCategory C]
    [Category* D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {A B : C} {c : 𝟙_ C ⟶ B ⊗ A}
    {e : A ⊗ B ⟶ 𝟙_ C} (h : A ◁ c ≫ (α_ A B A).inv ≫ e ▷ A = (ρ_ A).hom ≫ (λ_ A).inv) :
    F.obj A ◁ (ε F ≫ F.map c ≫ δ F B A) ≫ (α_ _ _ _).inv ≫ (μ F A B ≫ F.map e ≫ η F) ▷ F.obj A =
      (ρ_ _).hom ≫ (λ_ _).inv := by
  have h := congrArg
    (fun f => F.obj A ◁ ε F ≫ μ F A (𝟙_ C) ≫ F.map f ≫ δ F (𝟙_ C) A ≫ η F ▷ F.obj A) h
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [Functor.map_comp, map_whiskerRight, map_whiskerLeft, map_associator_inv,
      comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_δ_assoc]
  · simp

namespace HQFT.GCob

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w} [Group G]
  {E : PointedEilenbergMacLaneOne G X x}

/-- Every X-surface has a dual, the surface with the opposite orientation. -/
theorem exists_snake (M : XManifold.{0} X x 2) :
    ∃ (B : GCob E) (c : 𝟙_ (GCob E) ⟶ B ⊗ of M.toHomotopy) (e : of M.toHomotopy ⊗ B ⟶ 𝟙_ (GCob E)),
      of M.toHomotopy ◁ c ≫ (α_ _ B _).inv ≫ e ▷ of M.toHomotopy = (ρ_ _).hom ≫ (λ_ _).inv := by
  let C := M.cylinderCobordism
  have hE₀ : IsEmpty (cup C).xBase₀.M := inferInstanceAs (IsEmpty (HQFT.Model.emptyX X x 2).M)
  have hE₁ : IsEmpty (cap C).xBase₁.M := inferInstanceAs (IsEmpty (HQFT.Model.emptyX X x 2).M)
  have hE : IsEmpty (HomotopyXManifold.empty X x 2).M := inferInstance
  let c : (of (.empty X x 2) : GCob E) ⟶ of ((reverseManifold M).toHomotopy.sum M.toHomotopy) :=
    hom (.ofX (cup C) (.ofIsEmpty hE hE₀) (cupUnion M).ofSum)
  let e : (of (M.toHomotopy.sum (reverseManifold M).toHomotopy) : GCob E) ⟶ of (.empty X x 2) :=
    hom (.ofX (cap C) (capUnion M).ofSum (.ofIsEmpty hE hE₁))
  have hb : 𝟙 (of M.toHomotopy : GCob E) = hom (.ofX C (.refl _) (.refl _)) :=
    (hom_cylinder (M := M) fun _ => rfl).symm
  refine ⟨of (reverseManifold M).toHomotopy, c, e, ?_⟩
  change union (𝟙 (of M.toHomotopy)) c ≫ cyl (HomotopyXManifold.XHomeomorph.sumAssoc _ _ _).symm ≫
    union e (𝟙 (of M.toHomotopy)) =
      cyl (.sumEmpty _) ≫ cyl (HomotopyXManifold.XHomeomorph.emptySum _).symm
  have h₀ := (congrArg (union · c) hb).trans (union_ofX (W := C) (W' := cup C) (.refl M.toHomotopy)
    (.refl M.toHomotopy) (.ofIsEmpty hE hE₀) (cupUnion M).ofSum)
  have h₁ := (congrArg (union e ·) hb).trans (union_ofX (W := cap C) (W' := C) (capUnion M).ofSum
    (.ofIsEmpty hE hE₁) (.refl M.toHomotopy) (.refl M.toHomotopy))
  have h₂ := (congrArg (cyl (HomotopyXManifold.XHomeomorph.sumAssoc _ _ _).symm ≫ ·) h₁).trans
    (cyl_comp_hom _ _ _)
  refine (congrArg₂ (· ≫ ·) h₀ h₂).trans ((hom_comp_hom (GCobordism.isGluing_ofX (zigzag M)
    (a' := .sumEmpty M.toHomotopy) (c' := .emptySum M.toHomotopy) ?_ ?_ ?_)).trans
      ((hom_cylinder (M := M) ?_).trans (cyl_comp_cyl _ _).symm))
  · rintro (m | m | m) <;> rfl
  · rintro (m | m)
    exacts [rfl, hE.elim m]
  · rintro (m | m)
    exacts [hE.elim m, rfl]
  · rintro (m | m)
    exacts [rfl, hE.elim m]

/-- **A monoidal functor takes `G`-surfaces to finitely generated projective modules.** -/
theorem finite_projective_obj {k : Type w'} [CommRing k] (F : GCob E ⥤ ModuleCat.{w'} k)
    [F.Monoidal] (M : XManifold.{0} X x 2) : Module.Finite k (F.obj (of M.toHomotopy)) ∧
      Module.Projective k (F.obj (of M.toHomotopy)) := by
  obtain ⟨B, c, e, h⟩ := exists_snake (E := E) M
  exact ModuleCat.finite_projective_of_snake _ _ (F.map_snake h)

end HQFT.GCob

end
