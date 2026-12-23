import Canon.Lemmas.InfinityCat.DerivedCategory.GeneratorCompact.Detection
import Canon.Lemmas.InfinityCat.DerivedCategory.Reindex
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Complexes with homology in a single degree

A nontrivial ring, placed in any degree, gives an object of the derived infinity-category of its
modules.

## Main results

* `InfinityCat.exists_isZero_homology_iff`
-/

universe u

open CategoryTheory Limits Simplicial

namespace InfinityCat

/-- Over a nontrivial ring some complex has homology in one given degree only. -/
theorem exists_isZero_homology_iff (R : Type u) [Ring R] [Nontrivial R] (n : ℤ) :
    ∃ x : (derivedInfinityCategory (ModuleCat.{u} R)) _⦋0⦌,
      ∀ i, IsZero ((derivedUnderlying _ x).homology i) ↔ i ≠ n := by
  obtain ⟨x, φ, hφ⟩ := DerivedHo.exists_vertex_replacement.{u}
    ((CochainComplex.singleFunctor (ModuleCat.{u} R) (-n)).obj (ModuleCat.of R R))
  refine ⟨x, fun i => ?_⟩
  let e := asIso (HomologicalComplex.homologyMap φ (-i)) ≪≫ homologyReindexIso _ (-i) i (neg_neg i)
  refine ⟨fun h hi => ?_, fun hi => ?_⟩
  · subst hi
    exact not_subsingleton R (ModuleCat.subsingleton_of_isZero ((h.of_iso e).of_iso
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) (-i) _).symm))
  · exact (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) (-n) _ (-i)
      (by omega)).of_iso e.symm

end InfinityCat
