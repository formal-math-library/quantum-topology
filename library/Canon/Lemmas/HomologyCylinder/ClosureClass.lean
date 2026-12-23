/-
The fundamental class of the closure of a homology cylinder exists and is unique.
-/
import Canon.Lemmas.HomologyCylinder.ClosureManifold
import Canon.Lemmas.HomologyCylinder.SurfaceTop
import Canon.Lemmas.SingularHomology.Pair
import Canon.Lemmas.SingularHomology.RelativeFunctor

/-!
# The fundamental class of the closure

The image `S'` of the boundary in the closure is a copy of `Σ`, whose homology vanishes in the
degrees `2` and `3`, so `H₃(M̂) → H₃(M̂, S')` is bijective and exactly one class of `M̂` has the
image of the fundamental class of `M`.

## Main results

* `HomologyCylinder.surfaceHomeomorph`: the image of `∂M` in the closure is a copy of `Σ`.
* `HomologyCylinder.existsUnique_isClosureClass`: the closure class exists and is unique.
-/

open CategoryTheory AlgebraicTopology TopManifold Set

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g} (M : HomologyCylinder S)

/-- The composite `Σ → M → M̂` of `i₊` with the quotient map is injective. -/
theorem injective_toClosure_comp_plus : Function.Injective (M.toClosure.comp M.plus) := by
  intro x y h
  rcases toClosure_eq_iff.1 h with h | ⟨z, ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩⟩
  · exact M.isEmbedding_plus.injective h
  · exact (M.isEmbedding_plus.injective h₁).trans (eq_and_mem_boundary_of_plus_eq_minus h₂).1.symm
  · exact (eq_and_mem_boundary_of_plus_eq_minus h₁).1.trans (M.isEmbedding_plus.injective h₂).symm

/-- The image of the boundary in the closure is the image of `i₊`. -/
theorem image_manifoldBoundary :
    M.toClosure '' manifoldBoundary 3 M.carrier = range (M.toClosure.comp M.plus) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    rw [← M.range_union_range] at ha
    rcases ha with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨x, rfl⟩
    · exact ⟨x, toClosure_eq_iff.2 (Or.inr ⟨x, Or.inl ⟨rfl, rfl⟩⟩)⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨M.plus x, M.plus_mem_boundary x, rfl⟩

/-- The image of the boundary in the closure is a copy of `Σ`, through `i₊`. -/
def surfaceHomeomorph : S.carrier ≃ₜ ↥(M.toClosure '' manifoldBoundary 3 M.carrier) :=
  have := S.isOfType.compactSpace
  have := M.t2Space_closure
  ((M.toClosure.comp M.plus).continuous.isClosedEmbedding
    M.injective_toClosure_comp_plus).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr M.image_manifoldBoundary.symm)

/-- The homology of the image of the boundary vanishes in a degree in which that of `Σ` does. -/
theorem subsingleton_homology_image_boundary {i : ℕ}
    (h : Subsingleton ((singularHomologyB ℤ i).obj (TopCat.of S.carrier))) :
    Subsingleton ((singularChainComplexB ℤ
      ↥(M.toClosure '' manifoldBoundary 3 M.carrier)).homology i) :=
  (singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) i
    M.surfaceHomeomorph).toLinearEquiv.toEquiv.subsingleton_congr.1 h

/-- The inclusion of a space in its whole set induces a bijection in homology. -/
theorem bijective_homologyMap_toUniv (X : Type) [TopologicalSpace X] (i : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap (singularChainMap ℤ
      (⟨fun x => ⟨x, mem_univ x⟩, by fun_prop⟩ : C(X, (univ : Set X)))) i).hom := by
  exact ConcreteCategory.bijective_of_isIso (singularHomologyIsoOfHomeomorph
    (ModuleCat.of ℤ (ULift.{0} ℤ)) i (Homeomorph.Set.univ X).symm).hom

/-- **The fundamental class of the closure exists and is unique.** -/
theorem existsUnique_isClosureClass : ∃! w, M.IsClosureClass w := by
  set S' := M.toClosure '' manifoldBoundary 3 M.carrier
  have h3 := M.subsingleton_homology_image_boundary S.subsingleton_homology_three
  have h2 := M.subsingleton_homology_image_boundary S.subsingleton_homology_two
  have hinj : Function.Injective
      (relativeHomology.fromAbsolute ℤ (univ : Set M.Closure) S' (subset_univ _) 3).hom := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ :=
      (relativeHomology.fromAbsolute_eq_zero_iff ℤ _ _ (subset_univ S') 3 x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  have hsurj : Function.Surjective
      (relativeHomology.fromAbsolute ℤ (univ : Set M.Closure) S' (subset_univ _) 3).hom :=
    fun z => (relativeHomology.boundary_eq_zero_iff ℤ _ _ (subset_univ S') 2 z).1
      (Subsingleton.elim _ _)
  exact (Function.Bijective.comp ⟨hinj, hsurj⟩
    (bijective_homologyMap_toUniv M.Closure 3)).existsUnique _

end HomologyCylinder
