/-
Complexes of modules read from another degree.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Complexes read from another degree

* `FoamCat.offsetComplex`: the complex read from another degree.
* `FoamCat.nonempty_homology_offsetComplex`: its homology.
-/

universe u w

open CategoryTheory HomologicalComplex

noncomputable section

namespace FoamCat

variable {R : Type u} [CommRing R] (K : CochainComplex (ModuleCat.{w} R) ℤ)

/-- The complex with the term of degree `i + a` in degree `i`. -/
@[simps] def offsetComplex (a : ℤ) : CochainComplex (ModuleCat.{w} R) ℤ where
  X i := K.X (i + a)
  d i i' := K.d (i + a) (i' + a)
  shape i i' h := K.shape _ _ fun h' => h (by
    simp only [ComplexShape.up_Rel] at h' ⊢
    omega)

/-- The homology in another degree. -/
theorem nonempty_homology_offsetComplex (a i : ℤ) :
    Nonempty ((offsetComplex K a).homology i ≅ K.homology (i + a)) :=
  ⟨((offsetComplex K a).homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp)) ≪≫
    (K.homologyIsoSc' (i - 1 + a) (i + a) (i + 1 + a)
      ((CochainComplex.prev _ _).trans (by omega))
      ((CochainComplex.next _ _).trans (by omega))).symm⟩

end FoamCat

end
