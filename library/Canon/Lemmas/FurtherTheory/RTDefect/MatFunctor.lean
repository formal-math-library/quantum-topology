/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Preadditive/Mat.lean
  Copyright (c) 2021 Kim Morrison. Authors: Kim Morrison
-/
/-
The functor on completions under finite direct sums that extends a linear lax monoidal functor.
-/
import Canon.TensorCat.AdditiveCompletion

/-!
# Functors on completions under finite direct sums

An additive lax monoidal functor extends to the completions of two linear monoidal categories under
finite direct sums (`FurtherTheory.RTDefect.completedFunctor`): it is applied to the members of a
family and to the entries of a matrix, and its comparisons are the diagonal matrices of those of
the functor.
-/

open CategoryTheory MonoidalCategory TensorCat Mat_
open Functor.LaxMonoidal

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon TensorCat.matCompletionLinear

noncomputable section

universe w v v' u₁ u₂

namespace FurtherTheory.RTDefect

section Families

attribute [local simp] Mat_.id_apply eqToHom_map

variable {C : Type u₁} [Category.{v} C] [Preadditive C]
  {D : Type u₂} [Category.{v'} D] [Preadditive D] (F : C ⥤ D) [F.Additive]

/-- The functor on finite formal direct sums given by an additive functor: Mathlib's
`CategoryTheory.Functor.mapMat_`, for morphisms in any universes. -/
@[simps]
def matFunctor : Mat_ C ⥤ Mat_ D where
  obj M := ⟨M.ι, fun i => F.obj (M.X i)⟩
  map f i j := F.map (f i j)

/-- The functor on formal direct sums carries a monomial morphism to the monomial morphism of the
images of its components. -/
theorem matFunctor_map_mono {M N : Mat_ C} (e : M.ι → N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) :
    (matFunctor F).map (mono e φ) =
      mono (M := (matFunctor F).obj M) (N := (matFunctor F).obj N) e fun i => F.map (φ i) := by
  refine funext fun (i : M.ι) => funext fun (j : N.ι) => ?_
  change F.map (mono e φ i j) = _
  by_cases h : e i = j
  · subst h
    rw [mono_apply_self]
    exact (mono_apply_self (M := (matFunctor F).obj M) (N := (matFunctor F).obj N) e
      (fun i => F.map (φ i)) i).symm
  · rw [mono_apply_of_ne e φ h, F.map_zero]
    exact (mono_apply_of_ne (M := (matFunctor F).obj M) (N := (matFunctor F).obj N) e _ h).symm

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalCategory D] [MonoidalPreadditive D]
  [F.LaxMonoidal]

/-- The comparison of the extended functor with tensor products: the diagonal matrix of the
comparisons of the functor. -/
def matTensor (M N : Mat_ C) :
    (matFunctor F).obj M ⊗ (matFunctor F).obj N ⟶ (matFunctor F).obj (M ⊗ N) :=
  mono (M := Mat_.tensorObj ((matFunctor F).obj M) ((matFunctor F).obj N))
    (N := (matFunctor F).obj (Mat_.tensorObj M N)) id fun p => μ F (M.X p.1) (N.X p.2)

omit [MonoidalPreadditive C] [MonoidalPreadditive D] in
/-- The comparisons of the extended functor are natural in both families. -/
theorem matTensor_natural {M M' N N' : Mat_ C} (f : M ⟶ M') (g : N ⟶ N') :
    ((matFunctor F).map f ⊗ₘ (matFunctor F).map g) ≫ matTensor F M' N' =
      matTensor F M N ≫ (matFunctor F).map (f ⊗ₘ g) := by
  ext p q
  refine (comp_mono_apply (M := Mat_.tensorObj ((matFunctor F).obj M') ((matFunctor F).obj N'))
    (N := (matFunctor F).obj (Mat_.tensorObj M' N')) _ id Function.injective_id _ p q).trans ?_
  refine Eq.trans ?_ (mono_comp_apply
    (M := Mat_.tensorObj ((matFunctor F).obj M) ((matFunctor F).obj N))
    (N := (matFunctor F).obj (Mat_.tensorObj M N)) id _ _ p q).symm
  exact μ_natural F (f p.1 q.1) (g p.2 q.2)

/-- The extension of a lax monoidal functor to formal direct sums is lax monoidal. -/
@[instance_reducible]
def matFunctorLax : (matFunctor F).LaxMonoidal where
  ε := mono (M := (unitSingle : Mat_ D)) (N := (matFunctor F).obj (unitSingle : Mat_ C)) id
    fun _ => ε F
  μ := matTensor F
  μ_natural_left := by
    intro M M' f N
    have h := matTensor_natural F f (𝟙 N)
    rw [(matFunctor F).map_id] at h
    exact h
  μ_natural_right := by
    intro N N' M g
    have h := matTensor_natural F (𝟙 M) g
    rw [(matFunctor F).map_id] at h
    exact h
  associativity := by
    intro M N K
    rw [associator_hom_def, associator_hom_def, matFunctor_map_mono, whiskerRight_def,
      whiskerLeft_def, id_eq_mono, id_eq_mono]
    unfold matTensor
    erw [tensorHom_mono, tensorHom_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono,
      mono_comp_mono]
    refine mono_congr fun p => ⟨rfl, ?_⟩
    change ((μ F (M.X p.1.1) (N.X p.1.2) ⊗ₘ 𝟙 (F.obj (K.X p.2))) ≫
        μ F (M.X p.1.1 ⊗ N.X p.1.2) (K.X p.2) ≫
          F.map (α_ (M.X p.1.1) (N.X p.1.2) (K.X p.2)).hom) ≫ 𝟙 _ =
      (α_ (F.obj (M.X p.1.1)) (F.obj (N.X p.1.2)) (F.obj (K.X p.2))).hom ≫
        (𝟙 (F.obj (M.X p.1.1)) ⊗ₘ μ F (N.X p.1.2) (K.X p.2)) ≫
          μ F (M.X p.1.1) (N.X p.1.2 ⊗ K.X p.2)
    rw [Category.comp_id, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
    exact Functor.LaxMonoidal.associativity F _ _ _
  left_unitality := by
    intro M
    rw [leftUnitor_hom_def, leftUnitor_hom_def, matFunctor_map_mono, whiskerRight_def,
      id_eq_mono]
    unfold matTensor
    erw [tensorHom_mono, mono_comp_mono, mono_comp_mono]
    refine mono_congr fun p => ⟨rfl, ?_⟩
    change (λ_ (F.obj (M.X p.2))).hom ≫ 𝟙 _ =
      (ε F ⊗ₘ 𝟙 (F.obj (M.X p.2))) ≫ μ F (𝟙_ C) (M.X p.2) ≫ F.map (λ_ (M.X p.2)).hom
    rw [Category.comp_id, MonoidalCategory.tensorHom_id]
    exact Functor.LaxMonoidal.left_unitality F _
  right_unitality := by
    intro M
    rw [rightUnitor_hom_def, rightUnitor_hom_def, matFunctor_map_mono, whiskerLeft_def,
      id_eq_mono]
    unfold matTensor
    erw [tensorHom_mono, mono_comp_mono, mono_comp_mono]
    refine mono_congr fun p => ⟨rfl, ?_⟩
    change (ρ_ (F.obj (M.X p.1))).hom ≫ 𝟙 _ =
      (𝟙 (F.obj (M.X p.1)) ⊗ₘ ε F) ≫ μ F (M.X p.1) (𝟙_ C) ≫ F.map (ρ_ (M.X p.1)).hom
    rw [Category.comp_id, MonoidalCategory.id_tensorHom]
    exact Functor.LaxMonoidal.right_unitality F _

end Families

section Completions

variable {k : Type w} [Field k] {C : LinearMonoidalCat.{w, v, u₁} k}
  {D : LinearMonoidalCat.{w, v', u₂} k} (F : C ⥤ D) [F.Additive] [F.LaxMonoidal]

/-- The extension of an additive lax monoidal functor to the completions under finite direct sums:
it is applied to the members of a family and to the entries of a matrix, and its comparisons are the
diagonal matrices of those of the functor. -/
def completedFunctor : LaxMonoidalFunctor (additiveCompletion C) (additiveCompletion D) where
  obj := fun M : Mat_ C => ⟨M.ι, fun i => F.obj (M.X i)⟩
  map f i j := F.map (f i j)
  map_id M := (matFunctor F).map_id M
  map_comp f g := (matFunctor F).map_comp f g
  laxMonoidal :=
    { ε := mono (C := D) id fun _ => ε F
      μ := fun M N : Mat_ C => mono (C := D) id fun p => μ F (M.X p.1) (N.X p.2)
      μ_natural_left := (matFunctorLax F).μ_natural_left
      μ_natural_right := (matFunctorLax F).μ_natural_right
      associativity := (matFunctorLax F).associativity
      left_unitality := (matFunctorLax F).left_unitality
      right_unitality := (matFunctorLax F).right_unitality }

/-- Functors that agree on objects after composition have such extensions. -/
theorem completedFunctor_obj_obj {E : LinearMonoidalCat.{w, v', u₂} k} {F : C ⥤ D} [F.Additive]
    [F.LaxMonoidal] {G : D ⥤ E} [G.Additive] [G.LaxMonoidal] {H : C ⥤ E} [H.Additive]
    [H.LaxMonoidal] (h : ∀ X, G.obj (F.obj X) = H.obj X) (M : additiveCompletion C) :
    (completedFunctor G).obj ((completedFunctor F).obj M) = (completedFunctor H).obj M :=
  let N : Mat_ C := M
  congrArg (Mat_.mk N.ι) (funext fun i => h (N.X i))

end Completions

end FurtherTheory.RTDefect

end
