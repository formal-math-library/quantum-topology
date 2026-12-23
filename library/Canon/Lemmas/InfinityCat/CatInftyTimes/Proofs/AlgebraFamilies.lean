import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.AlgebraFamilies
import Canon.Lemmas.InfinityCat.CatInftyTimes.Proofs.CartesianStructure

/-!
# Families of monoidal infinity-categories

A monoid diagram of infinity-categories on the `n`-fold simplex category is an infinity-category
with `n` compatible monoidal structures.  It is the diagram of the products of an algebra for the
Cartesian product of infinity-categories, and so are all families of such diagrams.

See more: Lurie, *Higher algebra*, Proposition 2.4.2.5.

## Main results

* `InfinityCat.CatInftyTimes.exists_algebras_comp_product`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat FurtherNotions
open MonoidalClosed (curry uncurry)

noncomputable section

namespace InfinityCat.CatInftyTimes

/-- Infinity-categories with their products. -/
abbrev symmetricMonoidal : SymmetricMonoidalInfinityCategory.{u + 1} :=
  ⟨CatInftyTimes.{u}, proj, CartesianTuples.isSymmetricMonoidal_proj⟩

/-- **Families of monoid diagrams of infinity-categories** are, up to equivalence, those of the
products of families of algebras. -/
theorem exists_algebras_comp_product {n : ℕ} {K : SSet.{u + 1}}
    (m : K ⊗ NDelta.{u + 1} n ⟶ CatInfty.{u})
    (hm : ∀ k : K _⦋0⦌, IsMonoidDiagram (lift (SSet.const k) (𝟙 _) ≫ m)) :
    ∃ a : K ⟶ (algebraSections symmetricMonoidal.{u} n : SSet.{u + 1}), AreNaturallyEquivalent
      ((β_ _ _).hom ≫ uncurry (a ≫ (algebraSections _ n).ι) ≫ product) m := by
  have : Quasicategory CatInfty.{u} := quasicategory_catInfty
  obtain ⟨a, ha⟩ := exists_algebras_comp_cartesian (C := symmetricMonoidal)
    isCartesianStructure_product (curry ((β_ _ _).hom ≫ m)) fun k => by
      rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
      exact hm k
  refine ⟨a, ?_⟩
  have e : AreNaturallyEquivalent ((β_ K (NDelta n)).hom ≫
        uncurry ((a ≫ (algebraSections symmetricMonoidal n).ι) ≫ (ihom _).map product))
      ((β_ K (NDelta n)).hom ≫ uncurry (curry ((β_ (NDelta n) K).hom ≫ m))) := by
    rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
    exact (((ha.comp_left (snd _ _)).lift (fst _ _)).comp_right _).comp_left _
  rwa [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
    SymmetricCategory.symmetry_assoc] at e

end InfinityCat.CatInftyTimes

end
