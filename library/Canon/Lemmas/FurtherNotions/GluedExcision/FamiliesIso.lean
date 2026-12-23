import Canon.Lemmas.FactorizationHomology.SurfaceExcision.CollarReparam
import Canon.Lemmas.FurtherNotions.GluedExcision.DiscFamilies

/-!
# Isomorphic families of objects over the disc-like subsets

Naturally isomorphic functors on the disc-like open subsets of an interval have naturally
isomorphic extensions to finite families, by isomorphisms that keep the indices.

## Main definitions

* `FurtherNotions.GluedExcision.onFamiliesIso`: the isomorphism of the extensions.

## Main results

* `FurtherNotions.GluedExcision.areNaturallyEquivalentOver_onFamilies`: a map over the nerve of pointed
  finite sets takes the two extensions to maps that are equivalent over it.
-/

universe u

open CategoryTheory Set InfinityCat Simplicial MonoidalCategory CartesianMonoidalCategory
open FactorizationHomology (IntervalOp)

noncomputable section

namespace FurtherNotions.GluedExcision

open FactorizationHomology.IntervalOp (Disc)
open OperadicNerve.Fam (Component compComponent)

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type u}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {J : Set ℝ}
  {G G' : Disc.{u} J ⥤ C} (hG : KeepsDisjoint U G) (hG' : KeepsDisjoint U G')

variable (hC) in
/-- The morphism from the values of a functor on the members of a family to those of another one
that an isomorphism of functors gives. -/
def membersHom (α : G ≅ G') (X : IntervalOp.Fam.{u} J) :
    onMembers U hC G X ⟶ onMembers U hC G' X :=
  ⟨fun i => Sum.inr ⟨i, α.hom.app (member X i)⟩,
    OperadicNerve.Fam.isHom_diagonal (fun i => α.hom.app (member X i))
      fun i => (U.mapIso (α.app (member X i))).toEquiv.injective⟩

/-- The morphisms given by an isomorphism and its inverse are inverse to each other. -/
theorem membersHom_comp (α : G ≅ G') (X : IntervalOp.Fam.{u} J) :
    membersHom (U := U) hC α X ≫ membersHom hC α.symm X = 𝟙 _ :=
  Subtype.ext (funext fun i => congrArg (fun a => Sum.inr (Sigma.mk i a))
    (α.hom_inv_id_app (member X i)))

/-- Naturally isomorphic functors on the disc-like open subsets have naturally isomorphic
extensions to finite families. -/
def onFamiliesIso (α : G ≅ G') : onFamilies (hC := hC) hG ≅ onFamilies hG' :=
  NatIso.ofComponents (fun X => ⟨membersHom hC α X, membersHom hC α.symm X,
    membersHom_comp α X, membersHom_comp α.symm X⟩) fun {X Y} f => by
      refine Subtype.ext (funext fun i => ?_)
      change compComponent (onComponent G f i) (membersHom hC α Y).1 =
        compComponent ((membersHom hC α X).1 i) (onComponent G' f)
      dsimp only [membersHom, compComponent, Sum.elim_inr]
      rcases hi : f.down.1 i with _ | j
      · rw [onComponent_of_eq_none G f hi, onComponent_of_eq_none G' f hi]
        rfl
      · rw [onComponent_of_eq_some G f hi, onComponent_of_eq_some G' f hi]
        exact congrArg (fun a => Sum.inr (Sigma.mk j a)) (α.hom.naturality (memberIncl f hi))

/-- The isomorphism of the extensions to finite families keeps the indices. -/
theorem transformationFunctor_onFamiliesIso (α : G ≅ G') :
    transformationFunctor (onFamiliesIso (hC := hC) hG hG' α).hom ⋙
        OperadicNerve.Fam.indexFunctor U hC =
      CategoryTheory.Prod.snd (Fin 2) (IntervalOp.Fam.{u} J) ⋙ IntervalOp.Fam.index.{u} J := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, X⟩
    fin_cases i <;> rfl
  · rintro ⟨i, X⟩ ⟨i', X'⟩ ⟨l, f⟩
    fin_cases i <;> fin_cases i'
    · refine heq_of_eq ?_
      change OperadicNerve.Fam.Hom.index (𝟙 _ ≫ (onFamilies (hC := hC) hG).map f) = f.down.1
      rw [Category.id_comp, index_onFamilies]
    · refine heq_of_eq (funext fun k => ?_)
      refine (OperadicNerve.Fam.Hom.index_comp _ _ k).trans ?_
      exact congrFun (index_onFamilies (hC := hC) hG' f) k
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom l) (by decide)
    · refine heq_of_eq ?_
      change OperadicNerve.Fam.Hom.index (𝟙 _ ≫ (onFamilies (hC := hC) hG').map f) = f.down.1
      rw [Category.id_comp, index_onFamilies]

/-- A map over the nerve of pointed finite sets takes the extensions to finite families of
naturally isomorphic functors to maps that are naturally equivalent over it. -/
theorem areNaturallyEquivalentOver_onFamilies {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    [SSet.InnerFibration q] {F : OperadicNerve U hC ⟶ V} (hF : F ≫ q = OperadicNerve.proj U hC)
    (α : G ≅ G') :
    AreNaturallyEquivalentOver q (nerveMap (onFamilies hG) ≫ CoherentNerve.ofNerve _ ≫ F)
      (nerveMap (onFamilies hG') ≫ CoherentNerve.ofNerve _ ≫ F) := by
  let β := onFamiliesIso (hC := hC) hG hG' α
  refine areNaturallyEquivalentOver_of_transformation
    (nerveHomotopy β.hom ≫ CoherentNerve.ofNerve _ ≫ F)
    (ι₀_nerveHomotopy_assoc _ _) (ι₁_nerveHomotopy_assoc _ _) ?_ fun k => ?_
  · refine (congrArg (fun t => nerveHomotopy β.hom ≫ CoherentNerve.ofNerve _ ≫ t) hF).trans ?_
    refine Eq.trans ?_ (congrArg (fun t => fst _ Δ[1] ≫ nerveMap (onFamilies hG) ≫
      CoherentNerve.ofNerve _ ≫ t) hF).symm
    ext d x
    refine (OperadicNerve.proj_ofNerve _ _ d _).trans
      (Eq.trans ?_ (OperadicNerve.proj_ofNerve _ _ d _).symm)
    exact (congrArg (fun F => ((SimplexCategory.toCat.map
      (SSet.stdSimplex.objEquiv x.2)).toFunctor.prod'
        (show ComposableArrows (IntervalOp.Fam.{u} J) d.unop.len from x.1)) ⋙ F)
      (transformationFunctor_onFamiliesIso (hC := hC) hG hG' α)).trans
      (congrArg (fun F => (show ComposableArrows (IntervalOp.Fam.{u} J) d.unop.len from x.1) ⋙ F)
        (onFamilies_comp_indexFunctor (hC := hC) hG)).symm
  · exact isInvertibleEdge_of_edge_eq
      (f := (SSet.Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫
        nerveHomotopy β.hom))).map (CoherentNerve.ofNerve _ ≫ F)) rfl
      (((isInvertibleTransformation_nerveHomotopy_iff β.hom).2
        (fun X => inferInstance) k).map _)

end FurtherNotions.GluedExcision
