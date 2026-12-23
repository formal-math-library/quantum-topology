import Canon.LanglandsStatement.LocalSystem
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationLeft
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.Filtered.LeftKan

/-!
# The trivial local system

For a left fibration `W` and any `N` over the base there is a map from `W` to the mapping object
of `N` and `W` whose composite with evaluation is the projection: transport the point along the
arrow. For the de Rham prestack it is the trivial local system.

* `InfinityCat.mappingFibration.exists_uncurry_eq_fst`
* `LanglandsStatement.exists_trivialLocalSystem`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry InfinityCat
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}}

/-- The projection is the adjunct of a map into the mapping object. -/
theorem exists_uncurry_eq_fst (N W : Over S) (hW : SSet.leftFibrations W.hom) :
    ∃ τ : W ⟶ mappingFibration N W, (uncurry τ).left = pullback.fst W.hom N.hom := by
  obtain ⟨r, -, hr, her, -, -, -⟩ := exists_deformation W.hom N.hom hW
  let g : (arrowsOut N).obj W ⟶ W :=
    Over.homMk (r ≫ pullback.fst W.hom N.hom) (by
      rw [Category.assoc, pullback.condition]
      exact hr)
  refine ⟨ofAdjunct g, ?_⟩
  rw [← constTriple_adjunctMap]
  refine (congrArg (constTriple W.hom N.hom ≫ ·)
    (congrArg CommaMorphism.left (adjunct_ofAdjunct g))).trans ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) her)).trans (Category.id_comp _)

end InfinityCat.mappingFibration

namespace LanglandsStatement

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (Z : Prestack k)

/-- There is a trivial local system: a map whose adjunct is the projection. -/
theorem exists_trivialLocalSystem :
    ∃ τ : Z.obj ⟶ (localSystems X Z).obj,
      AreNaturallyEquivalentOver Z.obj.hom
        (pullback.map Z.obj.hom (schemeDeRham X).obj.hom (localSystems X Z).obj.hom
            (schemeDeRham X).obj.hom τ.left (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
          (universalLocalSystem X Z).left)
        (pullback.fst Z.obj.hom (schemeDeRham X).obj.hom) := by
  obtain ⟨τ, hτ⟩ := mappingFibration.exists_uncurry_eq_fst (schemeDeRham X).obj Z.obj Z.property
  refine ⟨τ, ?_⟩
  have := Z.property.innerFibration
  convert CatTransfer.areNaturallyEquivalentOver_rfl (q := Z.obj.hom)
    (pullback.fst Z.obj.hom (schemeDeRham X).obj.hom) using 2
  refine Eq.trans ?_ hτ
  refine congrArg (· ≫ (universalLocalSystem X Z).left) (pullback.hom_ext ?_ ?_)
  · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  · exact ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).trans
      (pullback.lift_snd _ _ _).symm

end LanglandsStatement
