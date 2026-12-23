/-
Vanishing of local homology and its detection by points, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.LocalHomology.Maps
import Canon.Published2.LocalHomology.Detection

/-!
# Vanishing and detection of local homology along a subset

The proofs say on the homology of all singular chains that the local homology along a subset
vanishes above a degree, and that its classes are detected by the points of the subset.  This is so
exactly when the official relative homology vanishes above the degree, and when the official
restriction to the points is injective.

## Main results

* `Published2.Links.LocalHomology.vanishesAbove_iff`
* `Published2.Links.LocalHomology.detectedByPoints_iff`
-/

universe u

open CategoryTheory Limits TopCat LocalHomologyPairs

namespace Published2.Links.LocalHomology

variable (R : Type u) [CommRing R] {M : Type u} [TopologicalSpace M] (n : ℕ) (K : Set M)

/-- **Vanishing of the local homology along a subset above a degree agrees**, for all subsets. -/
theorem vanishesAbove_iff :
    LocalHomologyPairs.VanishesAbove R n K ↔
      ∀ i : ℤ, n < i → IsZero ((relativeSingularHomologyFunctor R i).obj (pair (of M) Kᶜ)) := by
  have key : ∀ i : ℕ, (∀ a : LH R M K i, a = 0) ↔
      IsZero ((relativeSingularHomologyFunctor R (i : ℤ)).obj (pair (of M) Kᶜ)) := fun i => by
    rw [← (lhIso R K i).isZero_iff, ModuleCat.isZero_iff_subsingleton, subsingleton_iff_forall_eq 0]
  refine ⟨fun h i hi => ?_, fun h i hi => (key i).2 (h i (by exact_mod_cast hi))⟩
  lift i to ℕ using by omega
  exact (key i).1 (h i (by exact_mod_cast hi))

/-- **Detection of local homology classes by points**: the official restriction to the points is
injective, for all subsets and degrees. -/
theorem detectedByPoints_iff :
    LocalHomologyPairs.DetectedByPoints R n K ↔
      Function.Injective (Published2.LocalHomology.restrictToPoints R (of M) n K) := by
  have hinj : ∀ (L : Set M) (a : LH R M L n), (lhIso R L n).hom a = 0 ↔ a = 0 := fun L a =>
    map_eq_zero_iff _ (lhIso R L n).toLinearEquiv.injective
  rw [injective_iff_map_eq_zero]
  refine ((lhIso R K n).toLinearEquiv.forall_congr fun a => ?_)
  refine imp_congr (Iff.trans ?_ funext_iff.symm) (hinj K a).symm
  refine Iff.trans (forall₂_congr fun x hx => ?_) Subtype.forall.symm
  rw [← hinj]
  exact (congrArg (· = 0) (lhIso_lhMap_id R (Set.singleton_subset_iff.2 hx) n a)).to_iff

end Published2.Links.LocalHomology
