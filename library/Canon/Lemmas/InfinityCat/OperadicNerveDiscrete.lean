/-
The simplices of the operadic nerve between families with discrete spaces of morphisms.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.InfinityCat.CoherentDiscrete

/-!
# The discrete case of the operadic nerve

A simplex of the operadic nerve of a topological category, between whose vertices the spaces
of morphisms of families are discrete, is the simplex of a chain of composable morphisms of
families: it comes from the nerve of the category of families.

* `OperadicNerve.Fam.exists_eq_constSimplex`: the simplices of the mapping object of a discrete
  space of morphisms of families are constant.
* `OperadicNerve.exists_ofNerve_app_eq_of_discreteTopology`: a simplex with discrete spaces of
  morphisms between its vertices comes from the nerve.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace InfinityCat

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- When the space of morphisms between two families is discrete, every simplex of their
mapping object is constant. -/
theorem Fam.exists_eq_constSimplex {X Y : Fam U hC} [DiscreteTopology (X ⟶ Y)]
    (d : SimplexCategoryᵒᵖ) (s : (SimplicialCategory.sHom X Y).obj d) :
    ∃ f : X ⟶ Y, s = CoherentNerve.constSimplex f d := by
  obtain ⟨f, hf⟩ := TopCat.toSSet_simplex_eq_const (TopCat.of (X ⟶ Y)) d s
  refine ⟨f, hf.trans ?_⟩
  unfold CoherentNerve.constSimplex
  rw [Fam.homEquiv'_eq]
  rfl

/-- The discrete case: a simplex of the operadic nerve, between whose vertices the spaces of
morphisms of families are discrete, is the simplex of a chain of composable morphisms of
families. -/
theorem exists_ofNerve_app_eq_of_discreteTopology (d : SimplexCategoryᵒᵖ)
    (σ : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (Fam U hC))
    (h : ∀ i j, DiscreteTopology (σ.obj i ⟶ σ.obj j)) :
    ∃ x : (nerve (Fam U hC)).obj d, (CoherentNerve.ofNerve (Fam U hC)).app d x = σ :=
  CoherentNerve.exists_ofNerve_app_eq_of_discrete d σ fun i j d' s =>
    have := h i j
    Fam.exists_eq_constSimplex d' s

end OperadicNerve

end InfinityCat
