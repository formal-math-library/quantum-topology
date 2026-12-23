import Canon.Bridge.Proofs.InfinityCat.DerivedStable.Stable
import Canon.Lemmas.Algebra.Homology.DerivedCategory.FreeGenerator
import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingSubcategoryCompact
import Canon.Lemmas.InfinityCat.DerivedCategory.DerivedEquivalence
import Canon.Lemmas.InfinityCat.DerivedCategory.GeneratorCompact.Detection
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic

/-!
# The free module in every degree generates the derived infinity-category of a ring

Over any ring, vertices of the derived infinity-category of modules with quasi-isomorphisms from
the free module of rank one in one degree are compact in the homotopy category, and only zero
objects receive just one map from all of them; the homotopy category is locally small.

## Main results

* `InfinityCat.DerivedHo.exists_free_vertices`.
* `InfinityCat.DerivedHo.factorsFiniteSums_free_vertex`.
* `InfinityCat.DerivedHo.isZero_of_free_vertices`.
* `InfinityCat.DerivedHo.locallySmall_hoFunctor_moduleCat`.
-/

universe u

open CategoryTheory Limits Simplicial InfinityFoundations
open SSet (hoFunctor hoObj)
open CategoryTheory.Triangulated (CompactThick.factorsFiniteSums factorsFiniteSums_of_fullyFaithful)

noncomputable section

namespace InfinityCat.DerivedHo

attribute [local instance] HasDerivedCategory.standard

variable (R : Type u) [Ring R]

/-- The derived infinity-category has vertices under the free module of rank one in every degree,
by quasi-isomorphisms. -/
theorem exists_free_vertices :
    ∃ (s : ℤ → (derivedInfinityCategory (ModuleCat.{u} R)) _⦋0⦌)
      (i : ∀ n, (CochainComplex.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R) ⟶
        complexOf (s n)), ∀ n, QuasiIso (i n) := by
  choose s i hi using fun n : ℤ => exists_vertex_replacement.{u}
    ((CochainComplex.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R))
  exact ⟨s, i, hi⟩

variable {R} {n : ℤ} {x : (derivedInfinityCategory (ModuleCat.{u} R)) _⦋0⦌}

/-- In the derived category such a vertex is a shift of the free module of rank one. -/
theorem nonempty_toDerived_iso_free_shift
    (i : (CochainComplex.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R) ⟶ complexOf x)
    [QuasiIso i] :
    Nonempty ((toDerived (ModuleCat.{u} R)).obj (hoObj x) ≅
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))⟦-n⟧) :=
  ⟨toDerivedObjIso x ≪≫ (asIso (DerivedCategory.Q.map i)).symm ≪≫
    (((SingleFunctors.evaluation _ _ n).mapIso
      (DerivedCategory.singleFunctorsPostcompQIso (ModuleCat.{u} R))).app _).symm ≪≫
    (((DerivedCategory.singleFunctors (ModuleCat.{u} R)).shiftIso (-n) n 0
      (neg_add_cancel n)).app _).symm⟩

/-- Such a vertex is compact in the homotopy category. -/
theorem factorsFiniteSums_free_vertex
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
  obtain ⟨e⟩ := nonempty_toDerived_iso_free_shift i
  exact factorsFiniteSums_of_fullyFaithful (F := F)
    ((CompactThick.factorsFiniteSums.{u} _).prop_of_iso e.symm
      (ObjectProperty.le_shift _ (-n) _ DerivedCategory.factorsFiniteSums_free))

/-- Only zero objects receive just one map from each of the free vertices in all degrees. -/
theorem isZero_of_free_vertices {s : ℤ → (derivedInfinityCategory (ModuleCat.{u} R)) _⦋0⦌}
    (i : ∀ n, (CochainComplex.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R) ⟶
      complexOf (s n)) [∀ n, QuasiIso (i n)]
    (X : hoFunctor.obj (derivedInfinityCategory (ModuleCat.{u} R)))
    (h : ∀ n, Subsingleton ((hoObj (s n) : hoFunctor.obj _) ⟶ X)) : IsZero X := by
  let hC := isStableCategory_derivedInfinityCategory (ModuleCat.{u} R)
  let := hC.quasicategory
  let := hoPreadditive hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  let F : hoFunctor.obj (derivedInfinityCategory (ModuleCat.{u} R)) ⥤
      DerivedCategory (ModuleCat.{u} R) := toDerived _
  have : F.IsEquivalence := isEquivalence_toDerived.{_, u}
  refine IsZero.of_full_of_faithful_of_isZero F X
    (DerivedCategory.isZero_of_free_shift fun m f => ?_)
  obtain ⟨e⟩ := nonempty_toDerived_iso_free_shift (i (-m))
  let e' : ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))⟦m⟧ ≅
      F.obj (hoObj (s (-m))) := eqToIso (by rw [neg_neg]) ≪≫ e.symm
  obtain ⟨g, hg⟩ := F.map_surjective (e'.inv ≫ f)
  obtain ⟨g', hg'⟩ := F.map_surjective (0 : F.obj (hoObj (s (-m))) ⟶ F.obj X)
  rw [← cancel_epi e'.inv, comp_zero, ← hg, ← hg', (h (-m)).elim g g']

/-- The homotopy category of the derived infinity-category of modules is locally small. -/
theorem locallySmall_hoFunctor_moduleCat :
    LocallySmall.{u} (hoFunctor.obj (derivedInfinityCategory (ModuleCat.{u} R))) := by
  let F : hoFunctor.obj (derivedInfinityCategory (ModuleCat.{u} R)) ⥤
      DerivedCategory (ModuleCat.{u} R) := toDerived _
  have : F.IsEquivalence := isEquivalence_toDerived.{_, u}
  exact locallySmall_of_faithful F

end InfinityCat.DerivedHo
