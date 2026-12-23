import Canon.Lemmas.Algebra.Homology.DerivedCategory.FreeGenerator
import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingSubcategoryCompact
import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Cocomplete
import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Suspensions
import Canon.Lemmas.FurtherTheory.InfinityCat.ShiftsGenerate
import Canon.Lemmas.InfinityCat.DerivedCategory.DerivedEquivalence
import Canon.Lemmas.InfinityCat.DerivedCategory.GeneratorCompact.Detection
import Canon.Lemmas.InfinityCat.DerivedCategory.Reindex
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# The free module is a compact generator of the derived infinity-category

Over any ring `R`, commutative or not, an object of the derived infinity-category of modules whose
complex is quasi-isomorphic to `R` in one degree is a compact generator: maps out of it are the
elements of homology in that degree.

See more: Lurie, *Higher algebra*, Proposition 1.4.4.1.

## Main results

* `FurtherNotions.StableExample.isCompactGenerator_free`: free modules in one degree.
* `FurtherNotions.StableExample.exists_isCompactGenerator`: an object with homology `R`, in degree zero.
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat InfinityCat.DerivedHo
  FurtherTheory.DerivedInfinityCategory
open CategoryTheory.Triangulated (CompactThick.factorsFiniteSums factorsFiniteSums_of_fullyFaithful)
open scoped Cardinal

noncomputable section

namespace FurtherNotions.StableExample

attribute [local instance] HasDerivedCategory.standard

variable {R : Type u} [Ring R] {n : ℤ} {x : (derivedInfinityCategory (ModuleCat.{u} R)) _⦋0⦌}

/-- In the derived category a replacement of `R` in degree `n` is a shift of `R`. -/
theorem nonempty_toDerived_iso
    (i : (CochainComplex.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R) ⟶ complexOf x)
    [QuasiIso i] :
    Nonempty ((toDerived (ModuleCat.{u} R)).obj (hoObj x) ≅
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))⟦-n⟧) :=
  ⟨toDerivedObjIso x ≪≫ (asIso (DerivedCategory.Q.map i)).symm ≪≫
    (((SingleFunctors.evaluation _ _ n).mapIso
      (DerivedCategory.singleFunctorsPostcompQIso (ModuleCat.{u} R))).app _).symm ≪≫
    (((DerivedCategory.singleFunctors (ModuleCat.{u} R)).shiftIso (-n) n 0
      (neg_add_cancel n)).app _).symm⟩

/-- A replacement of `R` in degree `n` is compact in the homotopy category. -/
theorem factorsFiniteSums_free
    (i : (CochainComplex.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R) ⟶ complexOf x)
    [QuasiIso i] :
    letI := hoPreadditive (isStableCategory_derivedInfinityCategory (ModuleCat.{u} R))
    CompactThick.factorsFiniteSums.{u} (hoFunctor.obj (derivedInfinityCategory (ModuleCat.{u} R)))
      (hoObj x) := by
  let hC := isStableCategory_derivedInfinityCategory (ModuleCat.{u} R)
  let := hC.quasicategory
  let := hoPreadditive hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have : HasBinaryBiproducts (hoFunctor.obj (derivedInfinityCategory (ModuleCat.{u} R))) :=
    hasBinaryBiproducts_hoFunctor hC
  let F : hoFunctor.obj (derivedInfinityCategory (ModuleCat.{u} R)) ⥤
      DerivedCategory (ModuleCat.{u} R) := toDerived _
  have : F.IsEquivalence := isEquivalence_toDerived.{_, u}
  have : F.PreservesZeroMorphisms := inferInstance
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryProducts F
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
  obtain ⟨e⟩ := nonempty_toDerived_iso i
  exact factorsFiniteSums_of_fullyFaithful (F := F)
    ((CompactThick.factorsFiniteSums.{u} _).prop_of_iso e.symm
      (ObjectProperty.le_shift _ (-n) _ DerivedCategory.factorsFiniteSums_free))

variable (R) in
/-- The homotopy category of the derived infinity-category of modules is locally small. -/
theorem locallySmall_hoFunctor_derived :
    LocallySmall.{u} (hoFunctor.obj (derivedInfinityCategory (ModuleCat.{u} R))) := by
  let F : hoFunctor.obj (derivedInfinityCategory (ModuleCat.{u} R)) ⥤
      DerivedCategory (ModuleCat.{u} R) := toDerived _
  have : F.IsEquivalence := isEquivalence_toDerived.{_, u}
  exact locallySmall_of_faithful F

/-- **The free module is a compact generator**, placed in any degree. -/
theorem isCompactGenerator_free
    (i : (CochainComplex.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R) ⟶ complexOf x)
    [QuasiIso i] : IsCompactGenerator.{u} x := by
  have := locallySmall_hoFunctor_derived R
  refine FurtherTheory.isCompactGenerator_of_shifts
    (isStableCategory_derivedInfinityCategory (ModuleCat.{u} R))
    (isCocomplete_derivedInfinityCategory (ModuleCat.{u} R)) (factorsFiniteSums_free i)
    fun X hX => ?_
  let F : hoFunctor.obj (derivedInfinityCategory (ModuleCat.{u} R)) ⥤
      DerivedCategory (ModuleCat.{u} R) := toDerived _
  have : F.IsEquivalence := isEquivalence_toDerived.{_, u}
  obtain ⟨e⟩ := nonempty_toDerived_iso i
  refine IsZero.of_full_of_faithful_of_isZero F X
    (DerivedCategory.isZero_of_free_shift fun m f => ?_)
  obtain ⟨y, j, hj⟩ := exists_vertex_replacement.{u}
    ((CochainComplex.singleFunctor (ModuleCat.{u} R) (-m)).obj (ModuleCat.of R R))
  obtain ⟨e'⟩ := nonempty_toDerived_iso j
  have hy : IsShift (derivedInfinityCategory (ModuleCat.{u} R)) (m + n) x y :=
    isShift_of_derived_iso ((toDerivedObjIso y).symm ≪≫ e' ≪≫
      (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} R)) (-n) (m + n) (- -m) (by omega)).app _ ≪≫
      (shiftFunctor _ (m + n)).mapIso (e.symm ≪≫ toDerivedObjIso x))
  let a : ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))⟦m⟧ ≅
      F.obj (hoObj y) := eqToIso (by rw [neg_neg]) ≪≫ e'.symm
  obtain ⟨g, hg⟩ := F.map_surjective (a.inv ≫ f)
  obtain ⟨g', hg'⟩ := F.map_surjective (0 : F.obj (hoObj y) ⟶ F.obj X)
  rw [← cancel_epi a.inv, comp_zero, ← hg, ← hg', (hX _ y hy).elim g g']

variable (R) in
/-- An object of the derived infinity-category with homology `R`, in degree zero alone, is a compact
generator. -/
theorem exists_isCompactGenerator :
    ∃ x ∈ derivedGE (ModuleCat.{u} R) 0 ∩ derivedLE (ModuleCat.{u} R) 0,
      Nonempty ((derivedUnderlying _ x).homology 0 ≅ ModuleCat.of R R) ∧
        IsCompactGenerator.{u} x := by
  obtain ⟨x, i, hi⟩ := exists_vertex_replacement.{u}
    ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))
  have h : ∀ j : ℤ, Nonempty ((derivedUnderlying _ x).homology j ≅
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)).homology (-j)) :=
    fun j => ⟨(homologyReindexIso _ (-j) j (neg_neg j)).symm ≪≫
      (asIso (HomologicalComplex.homologyMap i (-j))).symm⟩
  refine ⟨x, ⟨fun j hj => ?_, fun j hj => ?_⟩, ?_, isCompactGenerator_free i⟩
  · exact (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 _ (-j)
      (by omega)).of_iso (h j).some
  · exact (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 _ (-j)
      (by omega)).of_iso (h j).some
  · exact ⟨(h 0).some ≪≫ HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _⟩

end FurtherNotions.StableExample
