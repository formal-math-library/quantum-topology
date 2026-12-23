import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Complexes with one cohomology object after an exact functor

Let an exact functor reflect zero objects.  A complex that it takes to an object in one degree is
itself an object in that degree.

## Main results

* `DerivedCategory.exists_single_of_mapDerivedCategory_iso`
-/

universe w w' v v' u u'

open CategoryTheory Limits

noncomputable section

namespace DerivedCategory

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **A complex taken to an object in one degree is an object in that degree**, for an exact functor
that reflects zero objects. -/
theorem exists_single_of_mapDerivedCategory_iso (hF : ∀ {M : C}, IsZero (F.obj M) → IsZero M)
    {K : DerivedCategory C} {L : D} {n : ℤ}
    (e : F.mapDerivedCategory.obj K ≅ (singleFunctor D n).obj L) :
    ∃ N : C, Nonempty (K ≅ (singleFunctor C n).obj N) ∧ Nonempty (F.obj N ≅ L) := by
  have h (i : ℤ) : (homologyFunctor D i).obj ((singleFunctor D n).obj L) ≅
      F.obj ((homologyFunctor C i).obj K) :=
    (homologyFunctor D i).mapIso e.symm ≪≫ (F.mapDerivedHomologyIso i).app K
  have : K.IsGE n := (isGE_iff K n).2 fun i hi =>
    hF ((isZero_of_isGE _ n i hi).of_iso (h i).symm)
  have : K.IsLE n := (isLE_iff K n).2 fun i hi =>
    hF ((isZero_of_isLE _ n i hi).of_iso (h i).symm)
  obtain ⟨N, ⟨i⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE K n
  exact ⟨N, ⟨i⟩, ⟨(singleFunctor D n).preimageIso
    ((F.mapDerivedCategorySingleFunctor n).symm.app N ≪≫ F.mapDerivedCategory.mapIso i.symm ≪≫ e)⟩⟩

end DerivedCategory

end
