import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# A nontrivial deformation gives a nonzero class

A map of triangles whose first component is invertible and whose source does not split is
invertible in the middle, when the third terms have only invertible nonzero maps between them and
there are no maps of degree minus one.  A sheaf on a product with a derived self-intersection of a
point is trivial as soon as restriction to the point has a section on pushforwards.  So the map of
comonads is invertible at a point where the deformation given by the kernel is nontrivial: the
class of the deformation need not be computed.

## Main results

* `CategoryTheory.Pretriangulated.isIso_hom₂_of_not_isSplitMono`
* `CategoryTheory.Adjunction.isIso_homEquiv_symm_of_section`
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Limits

section

open Pretriangulated

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **A map between triangles of which the first does not split.**  It is invertible in the middle
if it is so on the first terms, the third terms have only invertible nonzero maps between them and
the first term has no nonzero map to the shift by minus one of the third of the target. -/
theorem Pretriangulated.isIso_hom₂_of_not_isSplitMono {T T' : Triangle C}
    (hT : T ∈ distTriang C) (hT' : T' ∈ distTriang C) (a : T.obj₁ ≅ T'.obj₁)
    (m : T.obj₂ ⟶ T'.obj₂) (comm : T.mor₁ ≫ m = a.hom ≫ T'.mor₁) (hns : ¬IsSplitMono T.mor₁)
    (hsimple : ∀ θ : T.obj₃ ⟶ T'.obj₃, θ ≠ 0 → IsIso θ)
    (hvan : ∀ b : T.obj₁ ⟶ T'.obj₃⟦(-1 : ℤ)⟧, b = 0) : IsIso m := by
  obtain ⟨θ, h₁, h₂⟩ := complete_distinguished_triangle_morphism T T' hT hT' a.hom m comm
  have hθ : θ ≠ 0 := fun h0 => hns (by
    obtain ⟨r, hr⟩ := Triangle.coyoneda_exact₂ T' hT' m (by rw [← h₁, h0, comp_zero])
    refine IsSplitMono.mk' ⟨r ≫ a.inv, ?_⟩
    have h : (T.mor₁ ≫ r - a.hom) ≫ T'.mor₁ = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, ← hr, comm, sub_self]
    obtain ⟨b, hb⟩ := Triangle.coyoneda_exact₂ T'.invRotate (inv_rot_of_distTriang T' hT')
      (T.mor₁ ≫ r - a.hom) h
    have hb : T.mor₁ ≫ r = a.hom := sub_eq_zero.1 (hb.trans (by rw [hvan b]; exact zero_comp))
    rw [← Category.assoc, hb, a.hom_inv_id])
  have := hsimple θ hθ
  exact isIso₂_of_isIso₁₃ (Triangle.homMk T T' a.hom m θ comm h₁ h₂) hT hT' a.isIso_hom this

end

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D} {G : D ⥤ C}

/-- **A deformation with a section is trivial.**  Let `R` be a retraction of `F` that reflects
invertibility.  If `s : z ⟶ G P` lifts an isomorphism along the restriction `G P ⟶ R P`, its
adjunct `F z ⟶ P` is invertible. -/
theorem Adjunction.isIso_homEquiv_symm_of_section (adj : F ⊣ G) {R : D ⥤ C}
    [R.ReflectsIsomorphisms] (α : F ⋙ R ≅ 𝟭 C) {z : C} {P : D} (s : z ⟶ G.obj P)
    [IsIso (s ≫ α.inv.app (G.obj P) ≫ R.map (adj.counit.app P))] :
    IsIso ((adj.homEquiv z P).symm s) := by
  have h : R.map ((adj.homEquiv z P).symm s) =
      α.hom.app z ≫ s ≫ α.inv.app (G.obj P) ≫ R.map (adj.counit.app P) := by
    rw [adj.homEquiv_counit, R.map_comp]
    have := α.hom.naturality s
    dsimp at this
    rw [← reassoc_of% this, Iso.hom_inv_id_app_assoc]
  have : IsIso (R.map ((adj.homEquiv z P).symm s)) := h ▸ inferInstance
  exact isIso_of_reflects_iso _ R

end CategoryTheory
