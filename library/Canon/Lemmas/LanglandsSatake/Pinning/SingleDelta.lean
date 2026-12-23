import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Triangulated functors with a map to a functor of modules in degree zero

Let `L` be a triangulated functor of derived categories, `F` a functor of the abelian categories
and `τ` a natural map from `L` on the objects in degree zero to `F` placed in degree zero, the
values of `L` there lying in degrees `≤ 0`. If a short exact sequence stays short exact under `F`,
then `τ` carries the image under `L` of its connecting map to the connecting map of its image.

## Main results

* `LanglandsSatake.map_singleδ_comp`: the compatibility.
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Category Limits Pretriangulated DerivedCategory

namespace LanglandsSatake

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
  (L : DerivedCategory A ⥤ DerivedCategory B) [L.CommShift ℤ] [L.IsTriangulated]
  (F : A ⥤ B) [F.PreservesZeroMorphisms]
  (τ : singleFunctor A 0 ⋙ L ⟶ F ⋙ singleFunctor B 0)

/-- A map to an object in degree zero that completes the first square of the triangles of two
short exact sequences makes the connecting square commute. -/
theorem map_singleδ_comp {S : ShortComplex A} (hS : S.ShortExact) (hS' : (S.map F).ShortExact)
    [(L.obj ((singleFunctor A 0).obj S.X₁)).IsLE 0] :
    ShiftedHom.map hS.singleδ L ≫ (τ.app S.X₁)⟦(1 : ℤ)⟧' = τ.app S.X₃ ≫ hS'.singleδ := by
  obtain ⟨c₀, hc₂, hc₃⟩ := complete_distinguished_triangle_morphism _ _
    (L.map_distinguished _ hS.singleTriangle_distinguished) hS'.singleTriangle_distinguished
    (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f)
  let c : L.obj ((singleFunctor A 0).obj S.X₃) ⟶ (singleFunctor B 0).obj (F.obj S.X₃) := c₀
  let t : L.obj ((singleFunctor A 0).obj S.X₃) ⟶ (singleFunctor B 0).obj (F.obj S.X₃) :=
    τ.app S.X₃
  have hc : c = t := by
    refine sub_eq_zero.1 ?_
    have h0 : L.map ((singleFunctor A 0).map S.g) ≫ (c - t) = 0 := by
      rw [Preadditive.comp_sub, sub_eq_zero]
      exact hc₂.trans (τ.naturality S.g).symm
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _
      (L.map_distinguished _ hS.singleTriangle_distinguished) (c - t) h0
    have : ((L.obj ((singleFunctor A 0).obj S.X₁))⟦(1 : ℤ)⟧).IsLE (-1) :=
      TStructure.t.isLE_shift _ 0 1 (-1)
    let g' : (L.obj ((singleFunctor A 0).obj S.X₁))⟦(1 : ℤ)⟧ ⟶
        (singleFunctor B 0).obj (F.obj S.X₃) := g
    have hg0 : g = 0 := TStructure.t.zero g' (-1) 0
    rw [hg, hg0]
    exact comp_zero
  rw [show τ.app S.X₃ = c from hc.symm]
  exact hc₃

end LanglandsSatake

end
