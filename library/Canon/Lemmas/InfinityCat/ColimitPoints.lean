import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.PullbackComponents
import Canon.Lemmas.InfinityCat.StageComponents

/-!
# Points of colimits of spaces

A point of a colimit of spaces is, up to homotopy, that of a value of the diagram, for every
indexing simplicial set.

## Main results

* `InfinityCat.IsColimitCocone.exists_stage_point`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory
open ComplementaryLemmas.DeformationTheory (exists_edge_of_component homotopyHom_eq_of_point)
open FurtherTheory.AnimatedEquivalence (onePoint)

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- **A point of a colimit of spaces comes from a value of the diagram**, up to homotopy. -/
theorem InfinityCat.IsColimitCocone.exists_stage_point {K : SSet.{u + 1}}
    {h : K ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}}
    {x : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x)
    (k : SSet.Edge (CoherentNerve.vertexOf onePoint.{u}) x) :
    ∃ (v : K _⦋0⦌) (g : SSet.Edge (CoherentNerve.vertexOf onePoint.{u}) ((ι₀ ≫ h).app _ v)),
      Nonempty (SSet.Edge.CompStruct g (cylinderLeg h hh.1 v) k) := by
  obtain ⟨v, d, hd⟩ := hh.exists_stage_component
    (nerve.homEquiv (k.map componentsMap) (π₀.mk (X := onePoint.{u}.obj) default))
  obtain ⟨g, hg⟩ := exists_edge_of_component d
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (homotopyHom g ≫ homotopyHom (cylinderLeg h hh.1 v))
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff g (cylinderLeg h hh.1 v) c).2 hc.symm
  refine ⟨v, g, (TwoCells.nonempty_compStruct_iff _ _ _).2 (hc.symm.trans
    (homotopyHom_eq_of_point (nerve.homEquiv.injective
      (ConcreteCategory.hom_ext _ _ fun t => ?_))))⟩
  obtain ⟨p, rfl⟩ := π₀.mk_surjective (X := onePoint.{u}.obj) t
  refine (ConcreteCategory.congr_hom (nerve.homEquiv_comp (s.map componentsMap)) _).symm.trans
    ((congrArg (nerve.homEquiv ((cylinderLeg h hh.1 v).map componentsMap)) (hg _)).trans
      (hd.trans ?_))
  rw [Subsingleton.elim p default]
